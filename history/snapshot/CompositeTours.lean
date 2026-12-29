import RotationTours

/-!
# Optimal de Bruijn attractors at every order

This file closes the Core interface of RotationTours.lean. The main
results are build_core, all_orders and all_alphabets. See COMPOSITE.md
for the statement, proof map and build order.

We use zero-based positions. The symbols z and a represent 0 and 1.
A branch has a proper divisor d, direction s (true means negative)
and column c. A connector grows one layer at a time from S or H.
Its endpoint is the root of the ordinary group of least period d.
The framed walk records the actual lengths of all inserted subwalks.
Only timing calculations reduce those lengths modulo the order.
-/

namespace Attractors.Join

/-! ## Retaining the restriction on edges at the root of a group -/

section
variable {α : Type} {z a b : α} {x y root : Word α} {s t f : Walk α}
variable {d m k c l j p w : Nat}

/-- The extra information needed about a lifted class. Filling its varying
column with either of its letters recovers an endpoint. If one endpoint is
a rotation of the root, both endpoints have isolated zeros. -/
def RootRule (d : Nat) (z : α) (root x : Word α) :=
  5 ≤ d → d%2=1 → ∀ c, x c ≠ x (c+d) →
    ∀ i j r, i%d=c%d → j%d=c%d → fill d c x (x i) = rot root r →
      Isolated z (fill d c x (x j))

theorem rule_periodic (cy : Cyclic d x) (z : α) (root : Word α) :
    RootRule d z root x := by
  intro _ _ c ne
  exact False.elim (ne (by rw [Nat.add_comm c]; exact (congrFun cy _).symm))

theorem rot_fill (hd : 0<d) (j p : Nat) (x : Word α) (a : α) :
    fill d p (rot x j) a = rot (fill d (j+p) x a) j := by
  funext i
  simp only [fill,rot,add_both hd]

theorem RootRule.turn (cy : Cyclic k x) (hk : 0<k) (dk : d ∣ k)
    (h : RootRule d z root x) (j : Nat) : RootRule d z root (rot x j) := by
  intro five odd p change i u r hi hu eq
  have hd : 0<d := by omega
  have pc : x (j+p) ≠ x (j+p+d) := by
    unfold rot at change
    rwa [Nat.add_assoc]
  rw [rot_fill hd] at eq ⊢
  unfold rot at change
  let Y := fill d (j+p) x (x (j+i))
  have cY : Cyclic k Y := by
    funext n
    unfold Y
    simp only [rot,fill,Nat.add_mod k n d,Nat.mod_eq_zero_of_dvd dk,Nat.zero_add,Nat.mod_mod]
    split
    · rfl
    · exact congrFun cy _
  have ey : Y = rot root (r+(k-j%k)) := by
    rw [← cY.recover hk j,← rot_add]
    exact congrArg (fun v => rot v (k-j%k)) eq
  exact (h five odd _ pc _ _ _ ((add_both hd j _ _).mpr hi) ((add_both hd j _ _).mpr hu) ey).turn j

theorem Plan.root_rep (tree : Plan d w z root s t) (m : x ∈ s)
    (eq : x=rot root j) : x=root := by
  induction tree with
  | start => exact List.mem_singleton.mp m
  | step h _ _ _ _ _ fresh ih =>
    rcases List.mem_cons.mp m with e|e
    · exact False.elim (fresh (by rw [← e,eq]; exact h.pool.turns root (h.reps h.initial).2.2 j))
    exact ih e

theorem rule_bridge (h : Plan d w z (seed d z a) s t) (mem : x ∈ s)
    (ok : Allowed d z (seed d z a) x (fill d c x b))
    (fresh : fill d c x b ∉ t) (ne : a≠z)
    (hc : c<d) (lo : 0<l) (hi : l<m) (diff : b ≠ x c) :
    RootRule d z (seed d z a) (paint m d c l x b) := by
  intro five odd p change i j r ic jc eq
  have pc : p%d=c := by
    apply Classical.byContradiction
    intro bad
    exact change ((paint_column hc lo hi diff).2 _ _
      (by rwa [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]) (Nat.add_mod_right _ _).symm)
  have cy := (h.reps mem).1.2.1
  rw [restore hc pc cy] at eq ⊢
  have cases : ∀ u, u%d=p%d →
      paint m d c l x b u = b ∨ paint m d c l x b u = x c :=
    fun _ e => painted_value hc (by omega) (e.trans pc)
  have isRoot : x=seed d z a := by
    rcases cases i ic with e|e
    · rw [e] at eq
      exact False.elim (fresh (eq.symm ▸ h.pool.turns _ (h.reps h.initial).2.2 r))
    rw [e,fill_self hc cy] at eq
    exact h.root_rep mem eq
  rcases cases j jc with e|e
  · rw [e]; exact ok five odd isRoot
  rw [e,fill_self hc cy,isRoot]
  exact seed_isolated (by omega) ne

/-- The ordinary group construction, retaining the root-edge restriction
after lifting. -/
theorem Plan.with_rule (hm : 1<m) (ne : a≠z) (tree : Plan d w z (seed d z a) s t) :
    ∃ f, Loop (m*d) d w z (seed d z a) f ∧ (∀ x ∈ s, Aligned d f x) ∧
      f.length%(m*d)=t.length%(m*d) ∧
      ∀ y ∈ f, Packed d (m*d) t y ∧ RootRule d z (seed d z a) y := by
  induction tree with
  | start l nz =>
    obtain ⟨loop,aligned⟩ := loop_base l (Nat.dvd_mul_left d m) nz
    refine ⟨_,loop,fun x hx => by rwa [List.mem_singleton.mp hx],rfl,?_⟩
    intro y mem
    exact ⟨Or.inl mem,rule_periodic ((ring_pool l.2.1 l).cyclic y mem) _ _⟩
  | @step s t u x h mU adj ok lx nz fresh ih =>
    obtain ⟨s₀,hf,align,sz,all⟩ := ih
    have ⟨lu,left,mem⟩ := h.reps mU
    obtain ⟨c,b,hc,rfl⟩ := adj.bridge lu.2.1 lx.2.1
    let y := fill d c u b
    have hd := lu.1
    have cy := lu.2.1
    have pos := md_gt hd hm
    have dk : d ∣ m*d := Nat.dvd_mul_left _ _
    have ht := h.pool
    have diff : b ≠ u c := by
      intro e
      exact fresh (by rw [e,fill_self hc cy]; exact mem)
    obtain ⟨f,hf',keep,atL,size,all'⟩ :=
      intermediates hm hc lu diff left nz ht fresh hf (align u mU)
        (fun _ e => (all _ e).1) (m-1) (by omega)
    have miss : y ∉ f := by
      intro e
      rcases all' _ e with old|⟨n,pn,hn,j,eq⟩
      · rcases (all _ old).1 with m|⟨l,_⟩
        · exact fresh m
        exact l.2.2 d hd pos lx.2.1
      have fix : Cyclic d (rot (paint m d c n u b) j) := eq ▸ lx.2.1
      exact ((paint_primitive hc pn (by omega : n<m) diff).rotated j).2.2 _ hd pos fix
    have slot := paint_slot hc (by omega : m-1<m) u b
    rw [Nat.sub_add_cancel (by omega : 1≤m),paint_end cy hd (by omega) _ _ hc] at slot
    obtain ⟨g,hg,keep',al,len,more⟩ :=
      insert_ring (by omega) hf' atL lx dk (Nat.dvd_refl _) miss slot (lx.2.1.lit nz)
    have ht' : Pool d (ring y d ++ t) :=
      Pool.add (l:=[]) ht (ring_pool lx.2.1 lx) (ht.fresh hd lx.2.1 fresh)
    have sub : t ⊆ ring y d ++ t := fun _ e => List.mem_append.mpr (Or.inr e)
    refine ⟨g,hg,?_,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with e|e
      · rw [e]; exact al
      exact (align _ e).copy (keep.trans keep')
    · rw [len,List.length_append,ring_len,Nat.add_comm d,plus_mod (size.trans sz)]
    intro v hv
    rcases more _ hv with before|⟨j,rfl⟩
    · rcases all' _ before with e|⟨n,pn,hn,j,rfl⟩
      · exact ⟨(all _ e).1.more sub,(all _ e).2⟩
      have hn' : n<m := by omega
      have pack := packed_paint hc pn hn' diff cy (sub mem) (List.mem_append.mpr (Or.inl lx.base))
      have rule := rule_bridge h mU ok fresh ne hc pn hn' diff
      exact ⟨pack_rot ht' pack j hd,rule.turn (paint_cyc _ _ _ _ _ _) (by omega) dk j⟩
    exact ⟨Or.inl (List.mem_append.mpr (Or.inl (lx.mem_ring _))),
      rule_periodic (lx.2.1.rotated _) _ _⟩
end

/-! ## An adjacent pair or triple locates its own rotation -/

section
variable {α : Type} {x y : Word α} {z a : α} {d e k i j p r c u : Nat}

/-- Coordinates are normalized so the pair or triple of consecutive
    zeros begins at zero. Every other zero belongs to column c. -/
structure Cluster (k d c r : Nat) (z : α) (x : Word α) : Prop where
  five : 5≤d
  odd : d%2=1
  dk : d ∣ k
  big : d<k
  cr : c≤r
  bound : r≤2
  start : ∀ i, i≤r → x i = z
  shape : ∀ i, x i=z → i%k≤r ∨ i%d=c
  other : x (c+d)=z ∨ x (c+k-d)=z
  cy : Cyclic k x

theorem Cluster.long (h : Cluster k d c r z x) : d+d≤k :=
  strict_half h.dk h.big

theorem Cluster.far (h : Cluster k d c r z x) :
    ∃ i, d≤i+2 ∧ r<i ∧ i+2<k ∧ x i = z := by
  have := h.long
  have := h.five
  have := h.cr
  have := h.bound
  rcases h.other with e|e
  · exact ⟨_,by omega,by omega,by omega,e⟩
  exact ⟨_,by omega,by omega,by omega,e⟩

theorem Cluster.foot (h : Cluster k d c r z x) (eq : x i=z) : i%d≤r := by
  rcases h.shape i eq with e|e
  · have := h.bound
    have := h.five
    rw [← Nat.mod_mod_of_dvd i h.dk,Nat.mod_eq_of_lt (by omega : i%k<d)]
    exact e
  rw [e]; exact h.cr

theorem Cluster.tight (h : Cluster k d c r z x) (lo : 0<j) (hi : j≤2)
    (first : x i=z) (last : x (i+j)=z) : i%k+j≤r := by
  have := h.five
  have := h.big
  have := h.bound
  have a := h.foot first
  have b := h.foot last
  have eq : (i+j)%d=i%d+j := by
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega)]
  rw [eq] at b
  rcases h.shape i first with small|pc
  · rwa [show i%k = i%d by
      rw [← Nat.mod_mod_of_dvd i h.dk,Nat.mod_eq_of_lt (by omega : i%k<d)]]
  rcases h.shape _ last with small|qc
  · have step : (i+j)%k=i%d+j := by
      rw [← eq,← Nat.mod_mod_of_dvd (i+j) h.dk,Nat.mod_eq_of_lt (by omega : (i+j)%k<d)]
    have f : i%k=i%d := by
      have g := mod_cancel (by omega : j<k) (i:=i) (j:=i%d)
        (by rw [step,Nat.mod_eq_of_lt (by omega : i%d+j<k)])
      rwa [Nat.mod_eq_of_lt (by omega : i%d<k)] at g
    omega
  omega

theorem Cluster.unique (h : Cluster k d c r z x) (lo : 0<r)
    (a : x i=z) (b : x (i+r)=z) : i%k=0 := by
  have := h.tight lo h.bound a b
  omega

theorem Cluster.primitive (h : Cluster k d c r z x) (lo : 0<r) : Least x k := by
  have := h.five
  have := h.big
  refine ⟨by omega,h.cy,?_⟩
  intro i hi lt eq
  have e := h.unique (i:=i) lo ((congrFun eq 0).trans (h.start 0 (by omega)))
    ((congrFun eq r).trans (h.start r (Nat.le_refl r)))
  rw [Nat.mod_eq_of_lt lt] at e
  omega

theorem Cluster.not_run (h : Cluster k d c r z x) (lo : 0<r) : ¬AtMostTwo k 1 x := by
  have := h.bound
  have := h.five
  have := h.long
  intro few
  obtain ⟨i,_,large,upper,zero⟩ := h.far
  have last : x (k-1+1)=z := by
    rw [Nat.sub_add_cancel (by omega : 1≤k),← h.cy.coord k,Nat.mod_self]
    exact h.start _ (by omega)
  have a : x (k-1)≠x (k-1+1) := by
    intro eq
    have f := h.tight (by decide) (by decide) (eq.trans last) last
    rw [Nat.mod_eq_of_lt (by omega : k-1<k)] at f
    omega
  have b : x r≠x (r+1) := by
    intro eq
    have f := h.tight (by decide) (by decide) (h.start r (Nat.le_refl _))
      (eq.symm.trans (h.start r (Nat.le_refl _)))
    rw [Nat.mod_eq_of_lt (by omega : r<k)] at f
    omega
  have g : x i≠x (i+1) := by
    intro eq
    have f := h.tight (by decide) (by decide) zero (eq.symm.trans zero)
    rw [Nat.mod_eq_of_lt (by omega : i<k)] at f
    omega
  have f := few _ _ _ a b g (by
    rw [Nat.mod_eq_of_lt (by omega : k-1<k),Nat.mod_eq_of_lt (by omega : r<k)]; omega)
  rw [Nat.mod_eq_of_lt (by omega : k-1<k),Nat.mod_eq_of_lt (by omega : r<k),
      Nat.mod_eq_of_lt (by omega : i<k)] at f
  omega

theorem Cluster.smaller (h : Cluster k d c 1 z x) (g : Cluster k e u 1 z x)
    (lt : d<e) : False := by
  have := h.odd
  have := g.odd
  have := h.cr
  have := g.cr
  have := h.five
  have := h.long
  rcases h.other with hz|hz
  · have t := g.foot hz
    rw [Nat.mod_eq_of_lt (by omega : c+d<e)] at t
    omega
  have t := g.foot hz
  have q : (c+k-d+d)%e=c := by
    rw [Nat.sub_add_cancel (by omega : d≤c+k),Nat.add_mod,Nat.mod_eq_zero_of_dvd g.dk,
      Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : c<e)]
  rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : (c+k-d)%e+d<e)] at q
  omega

theorem Cluster.identify (h : Cluster k d c 1 z x) (g : Cluster k e u 1 z y)
    (eq : x = rot y j) : d=e ∧ c=u ∧ x=y ∧ j%k=0 := by
  have zero := g.unique (i:=j) (by decide)
    ((congrFun eq.symm 0).trans (h.start 0 (by decide)))
    ((congrFun eq.symm 1).trans (h.start 1 (by decide)))
  rw [← g.cy.reduce j,zero,rot_zero] at eq
  subst y
  have de : d=e := Nat.le_antisymm (Nat.le_of_not_lt (g.smaller h)) (Nat.le_of_not_lt (h.smaller g))
  subst e
  obtain ⟨i,_,lo,hi,hit⟩ := h.far
  have a := h.shape _ hit
  have b := g.shape _ hit
  rw [Nat.mod_eq_of_lt (by omega : i<k)] at a b
  exact ⟨rfl,by omega,rfl,zero⟩

theorem Cluster.pair_triple (h : Cluster k d c 1 z x) (g : Cluster k e u 2 z y)
    (eq : y=rot x j) : False := by
  have := h.tight (i:=j) (by decide : 0<2) (by decide)
    ((congrFun eq.symm 0).trans (g.start 0 (by decide)))
    ((congrFun eq.symm 2).trans (g.start 2 (by decide)))
  omega

theorem Cluster.no_triple (h : Cluster k d c 2 z x) (col : Column e p x)
    (ge : 1<e) (lt : e<k) (dvd : e ∣ k) : False := by
  have le := strict_half dvd lt
  have := h.five
  have := h.long
  have mirror : ∀ j, j ≤ 2 → j%e ≠ p%e → x (j+e)=z := by
    intro j lo ne
    exact (col.2 j (j+e) ne (Nat.add_mod_right _ _).symm).symm.trans (h.start j lo)
  by_cases mid : 1%e=p%e
  · have a := mirror 0 (by decide) (by rw [← mid,Nat.mod_eq_of_lt ge,Nat.zero_mod]; omega)
    have ne : 2%e ≠ p%e := by rw [← mid]; exact mod_step (by decide) ge 1
    have b := mirror 2 (by decide) ne
    rw [Nat.zero_add] at a
    rw [Nat.add_comm] at b
    have f := h.unique (by decide) a b
    rw [Nat.mod_eq_of_lt lt] at f
    omega
  have b := mirror 1 (by decide) mid
  have first : 0%e=p%e := by
    apply Classical.byContradiction
    intro ne
    have a := mirror 0 (by decide) ne
    rw [Nat.zero_add] at a
    rw [Nat.add_comm] at b
    have f := h.tight (by decide : 0<1) (by decide) a b
    rw [Nat.mod_eq_of_lt lt] at f
    omega
  by_cases two : e=2
  · subst e
    have f := h.unique (by decide) (h.start 1 (by decide)) b
    rw [Nat.mod_eq_of_lt (by omega : 1<k)] at f
    omega
  have ne : 2%e ≠ p%e := by rw [← first,Nat.mod_eq_of_lt (by omega : 2<e),Nat.zero_mod]; omega
  have a := mirror 2 (by decide) ne
  rw [Nat.add_comm] at b a
  rw [show e+2=e+1+1 by omega] at a
  have f := h.tight (by decide : 0<1) (by decide) b a
  rw [Nat.mod_eq_of_lt (by omega : e+1<k)] at f
  omega
end

/-! ## Separating exceptional words from ordinary bridges -/

section
variable {α : Type} {x y : Word α} {z a : α} {d e k i j p r c u : Nat}

/-- No smaller-period constant column may pass through the extra zero.
Indeed the points at distance ±e would both have to lie in column c. -/
theorem Cluster.center (h : Cluster k d c 1 z x)
    (ge : 1<e) (lt : e<k) (dvd : e ∣ k) (col : Column e p x) :
    (1-c)%e=p%e := by
  have := h.five
  have := h.cr
  have := h.long
  have := strict_half dvd lt
  let v := 1-c
  have hv : v≤1 := by unfold v; omega
  apply Classical.byContradiction
  intro bad
  have f : (v+k-e)%e=v%e := by
    rw [← Nat.add_mod_right (v+k-e) e,Nat.sub_add_cancel (by omega : e≤v+k),
      Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,Nat.add_zero,Nat.mod_mod]
  have a := (col.2 v (v+e) bad (Nat.add_mod_right _ _).symm).symm.trans (h.start v hv)
  have b := (col.2 v (v+k-e) bad f.symm).symm.trans (h.start v hv)
  have m := h.shape _ a
  have n := h.shape _ b
  rw [Nat.mod_eq_of_lt (by omega : v+e<k)] at m
  rw [Nat.mod_eq_of_lt (by omega : v+k-e<k)] at n
  have mc : (v+e)%d=c := m.resolve_left (by omega)
  have nc : (v+k-e)%d=c := n.resolve_left (by omega)
  have u : (v+e+(v+k-e))%d=(c+c)%d := by rw [Nat.add_mod,mc,nc]
  rw [show v+e+(v+k-e)=v+v+k by omega,Nat.add_mod (v+v),Nat.mod_eq_zero_of_dvd h.dk,
    Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : v+v<d),
    Nat.mod_eq_of_lt (by omega : c+c<d)] at u
  unfold v at u
  omega

/-- Deleting the extra zero is forced. The other column is fixed, so
    every zero of the varying column would produce an adjacent pair. -/
theorem Cluster.erase_forced (h : Cluster k d c 1 z x)
    (ge : 1<e) (lt : e<k) (dvd : e ∣ k) (col : Column e p x)
    (binary : ∀ i, x i=z ∨ x i=a) :
    (1-c)%e=p%e ∧
    (∀ i, i%e=p%e → i%k≠1-c → x i=a) ∧
    ∃ j, j%e=p%e ∧ x j=a := by
  have f := h.center ge lt dvd col
  have := h.five
  have := h.cr
  have := h.long
  have := strict_half dvd lt
  have avoid : ∀ i, i%e=p%e → i%k≠1-c → x i=a := by
    intro i ei dif
    apply (binary i).resolve_left
    intro zero
    by_cases b : c=1
    · subst c
      have pi : p%e=0 := by simpa using f.symm
      have b : x (i+1)=z := by
        have hc : (i+1)%e=1%e := by rw [← Nat.mod_add_mod,ei,pi,Nat.zero_add]
        exact (col.2 _ 1 (by rw [hc,pi,Nat.mod_eq_of_lt ge]; omega) hc).trans (h.start 1 (by decide))
      exact dif (h.unique (by decide) zero b)
    have b0 : c=0 := by omega
    subst c
    have pi : p%e=1 := by simpa [Nat.mod_eq_of_lt ge] using f.symm
    let r := i+k-1
    have q : r+1=i+k := by unfold r; omega
    have ep : (r+1)%e=1 := by
      rw [q,Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,Nat.add_zero,Nat.mod_mod,ei,pi]
    have rm : r%e=0%e := mod_cancel ge (by simpa [Nat.mod_eq_of_lt ge] using ep)
    have b : x r=z :=
      (col.2 _ _ (by rw [rm,pi,Nat.zero_mod]; omega) rm).trans (h.start 0 (by decide))
    have last : x (r+1)=z := by rw [q,Nat.add_comm]; exact (congrFun h.cy _).trans zero
    have rez := h.unique (by decide) b last
    have fin := plus_mod (rez.trans (Nat.zero_mod k).symm) 1
    rw [q,Nat.add_mod_right,Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1<k)] at fin
    exact dif fin
  refine ⟨f,avoid,1-c+e,?_,?_⟩
  · rwa [Nat.add_mod_right]
  apply avoid
  · rwa [Nat.add_mod_right]
  rw [Nat.mod_eq_of_lt (by omega : 1-c+e<k)]
  omega

def Ordinary (k d : Nat) (z a : α) (x : Word α) :=
  ∃ t, Pool d t ∧ (∀ y ∈ t, Least y d) ∧ Packed d k t x ∧ RootRule d z (seed d z a) x

theorem Ordinary.turn (h : Ordinary k d z a x) (hd : 1<d) (dk : d ∣ k)
    (hk : d<k) (j : Nat) : Ordinary k d z a (rot x j) := by
  obtain ⟨t,ht,all,pack,rule⟩ := h
  have cy : Cyclic k x := by
    rcases pack with m|⟨l,_⟩
    · exact (ht.cyclic _ m).multiple dk
    exact l.2.1
  refine ⟨t,ht,all,?_,rule.turn cy (by omega) dk j⟩
  obtain ⟨m,e⟩ := dk
  rw [Nat.mul_comm] at e
  subst k
  exact pack_rot ht pack j (by omega)

theorem Ordinary.distinct (h : Ordinary k d z a x) (g : Ordinary k e z a x)
    (hd : 1<d) (he : 1<e) (dk : d ∣ k) (ek : e ∣ k)
    (pd : d<k) (pe : e<k) : d=e := by
  obtain ⟨_,_,small,f,_⟩ := h
  obtain ⟨_,_,large,g,_⟩ := g
  rcases Nat.lt_trichotomy d e with lt|eq|lt
  · exact False.elim (groups_disjoint (by omega) lt pe ek small large f g)
  · exact eq
  exact False.elim (groups_disjoint (by omega) lt pd dk large small g f)

theorem Ordinary.no_triple (g : Ordinary k e z a x) (ge : 1<e) (lt : e<k) (dvd : e ∣ k)
    (h : Cluster k d c 2 z x) : False := by
  obtain ⟨_,p,_,m,_⟩ := g
  rcases m with m|⟨_,_,⟨_,col⟩,_⟩
  · exact (h.primitive (by decide)).2.2 _ (by omega) lt (p.cyclic _ m)
  exact h.no_triple col ge lt dvd

/-- The regular recovery is either full-period, or the single-zero
    d-root. In the second case the forbidden edge decides the issue. -/
theorem Ordinary.no_pair (g : Ordinary k e z a x) (ge : 1<e) (lt : e<k) (dvd : e ∣ k)
    (h : Cluster k d c 1 z x) (bin : ∀ i, x i=z ∨ x i=a)
    (hy : ∀ i, y i = if i%k=1-c then a else x i)
    (regular : Least y k ∨ (Least y d ∧ ∃ r, y=rot (seed d z a) r)) : False := by
  obtain ⟨t,pt,all,m,rule⟩ := g
  rcases m with m|⟨_,_,⟨p,col⟩,more⟩
  · exact (h.primitive (by decide)).2.2 _ (by omega) lt (pt.cyclic _ m)
  obtain ⟨slot,force,j,hj,val⟩ := h.erase_forced ge lt dvd col bin
  have := h.five
  have := h.long
  have := h.cr
  have fillEq : fill e p x (x j)=y := by
    funext i
    rw [fill,val,hy]
    by_cases hit : i%k=1-c
    · have eq : i%e=p%e := by rw [← Nat.mod_mod_of_dvd i dvd,hit,slot]
      rw [if_pos eq,if_pos hit]
    rw [if_neg hit]
    split
    · exact (force _ (by assumption) hit).symm
    · rfl
  have proper : Least y e := fillEq ▸ all _ (more _ col.1 _ hj)
  rcases regular with full|⟨root,r,eq⟩
  · exact full.2.2 _ (by omega) lt proper.2.1
  have same : d=e := by
    have := Nat.le_of_dvd root.1 (proper.divides root.2.1)
    have := Nat.le_of_dvd proper.1 (root.divides proper.2.1)
    omega
  subst e
  have iso := rule h.five h.odd _ col.1 j (1-c) r hj slot (fillEq.trans eq)
  have zero : ∀ i, i≤1 → fill d p x (x (1-c)) i=z := by
    intro i lo
    unfold fill
    split
    · exact h.start _ (by omega)
    exact h.start _ lo
  exact iso 0 (zero 0 (by decide)) (zero 1 (by decide))
end

/-! ## Regular intermediate columns -/

section
variable {α : Type} {x y : Word α} {a z : α} {d k e i j l m c : Nat}

theorem Least.order_eq (h : Least x d) (g : Least x k) : d=k :=
  Nat.le_antisymm (Nat.le_of_dvd g.1 (h.divides g.2.1))
    (Nat.le_of_dvd h.1 (g.divides h.2.1))

def NoSmaller (k d : Nat) (x : Word α) :=
  ∀ e, 0<e → e<d → ¬AtMostTwo k e x

theorem NoSmaller.turn (hk : 0<k) (cy : Cyclic k x) (h : NoSmaller k d x)
    (j : Nat) : NoSmaller k d (rot x j) := by
  intro e pos lt few
  have back := few.turn hk (k-j%k)
  rw [cy.recover hk j] at back
  exact h _ pos lt back

structure Row (k d : Nat) (z a : α) (x : Word α) : Prop where
  full : Least x k
  two : AtMostTwo k d x
  small : NoSmaller k d x
  alone : Isolated z x
  excluded : ¬ Ordinary k d z a x

theorem Row.turn (h : Row k d z a x) (hd : 1<d) (dk : d ∣ k) (lt : d<k) (i : Nat) :
    Row k d z a (rot x i) := by
  refine ⟨h.full.rotated i,h.two.turn h.full.1 i,
    h.small.turn h.full.1 h.full.2.1 i,h.alone.turn _,?_⟩
  intro g
  have back := g.turn hd dk lt (k-i%k)
  rw [h.full.2.1.recover h.full.1 i] at back
  exact h.excluded back

theorem Row.distinct (h : Row k d z a x) (g : Row k e z a x)
    (hd : 0<d) (he : 0<e) : d=e := by
  rcases Nat.lt_trichotomy d e with lt|eq|lt
  · exact False.elim (g.small _ hd lt h.two)
  · exact eq
  exact False.elim (h.small _ he lt g.two)

theorem Ordinary.small (h : Ordinary k d z a x) (dk : d ∣ k) (lt : d<k)
    (full : Least x k) : NoSmaller k d x := by
  obtain ⟨_,_,all,pack,_⟩ := h
  rcases pack with mem|⟨l,_,⟨c,col⟩,ends⟩
  · have := full.order_eq (all _ mem); omega
  intro e pos smaller few
  exact columns_disjoint pos smaller dk lt l.2.1 col few
    (fun i e => Or.inl (all _ (ends _ col.1 _ e)))

theorem Row.no_group (h : Row k d z a x) (g : Ordinary k e z a x)
    (hd : 0<d) (he : 0<e) (ek : e ∣ k) (lt : e<k) : False := by
  rcases Nat.lt_trichotomy d e with g1|rfl|g2
  · exact g.small ek lt h.full _ hd g1 h.two
  · exact h.excluded g
  obtain ⟨_,_,all,pack,_⟩ := g
  rcases pack with mem|⟨_,two,_⟩
  · have := h.full.order_eq (all _ mem); omega
  exact h.small _ he g2 two

theorem paint_single (hd : 1<d) (a z : α) :
    fill d 0 (const a) z = rot (seed d z a) (d-1) := by
  funext i
  have hi := Nat.mod_lt i (by omega : 0<d)
  simp only [rot,seed,run,canon,fill,Nat.zero_mod,const]
  rw [← Nat.add_mod_mod (d-1)]
  by_cases zero : i%d=0
  · rw [zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega : d-1<d),if_pos rfl,if_neg (by omega)]
  rw [if_neg zero,Nat.mod_eq_sub_mod (by omega : d≤d-1+i%d),
      Nat.mod_eq_of_lt (by omega : d-1+i%d-d<d),if_pos (by omega)]

theorem plain_row (hd : 1<d) (lo : 2≤l) (hi : l<m) (ne : a≠z) :
    Row (m*d) d z a (paint m d 0 l (const a) z) := by
  have hp : 0<d := by omega
  let X := paint m d 0 l (const a) z
  have diff : z ≠ const a 0 := Ne.symm ne
  have full := paint_primitive hp (by omega : 0<l) hi diff
  have col := paint_column hp (by omega : 0<l) hi diff
  have dk : d ∣ m*d := Nat.dvd_mul_left _ _
  have size := md_gt hp (by omega : 1<m)
  have outside : ∀ j, j%d≠0 → X j=a := fun j h => paint_clear h _ _ _ _
  have nz : ∀ j, X j=z → j%d=0 := fun j h =>
    Classical.byContradiction (fun bad => ne ((outside _ bad).symm.trans h))
  let p := 0+(l-1)*d
  have pc : p%d=0 := by simp [p]
  have fix := restore hp pc (const_cyc d a) m l z
  have zero : X 0=z := by
    simpa [show 0<l by omega] using paint_at hp (by omega : 0<m) 0 l (const a) z
  have next : X d=z := by
    simpa [show 1<l by omega] using paint_at hp (by omega : 1<m) 0 l (const a) z
  have constFix : fill d p X a = const a := (fix a).trans (fill_self hp (const_cyc d a))
  have both : ∀ j, j%d=p%d → Least (fill d p X (X j)) d ∨
      ∀ i, ∃ r, r%(m*d)≠i%(m*d) ∧ X r ≠ fill d p X (X j) r := by
    intro j eq
    rcases painted_value (m:=m) (x:=const a) (b:=z) (l:=l) hp (by omega) (eq.trans pc) with e|e
    · left
      change X j=z at e
      rw [e,fix,paint_single hd]
      exact (run_least (k:=d) ne (by omega : 0<d-1) (by omega)).rotated _
    right
    change X j=a at e
    rw [e,constFix]
    intro i
    by_cases hit : i%(m*d)=0
    · exact ⟨d,by rw [hit,Nat.mod_eq_of_lt size]; omega,by rw [next]; exact Ne.symm ne⟩
    exact ⟨0,by rw [Nat.zero_mod]; exact Ne.symm hit,by rw [zero]; exact Ne.symm ne⟩
  refine ⟨full,paint_two hp (by omega : 0<l) hi _ _,?_,?_,?_⟩
  · intro e pe lt few
    exact columns_disjoint pe lt dk size full.2.1 col few both
  · intro i hz hz'
    exact mod_step (by decide) hd i ((nz _ hz').trans (nz _ hz).symm)
  · rintro ⟨t,_,all,pack,_⟩
    rcases pack with mem|⟨_,_,_,ends⟩
    · have := full.order_eq (all _ mem); omega
    obtain ⟨_,ha⟩ := paint_switch hp (by omega : 0<l) hi (const a) z
    have e : (p+d)%d=p%d := Nat.add_mod_right _ _
    have f : fill d p X (X (p+d)) ∈ t := ends p col.1 _ e
    change X (p+d)=a at ha
    rw [ha,constFix] at f
    exact (all _ f).2.2 1 (by decide) hd rfl
end

/-! ## Growing a zero column in either direction -/

section
variable {α : Type} {a z : α} {d m k l j i r c n : Nat} {s : Bool}

/-- A row grows in either direction, beginning at the origin. -/
def ray (s : Bool) (k d n : Nat) := if s then k-n*d else n*d
def frontier (s : Bool) (d l : Nat) := if s then (l-1)*d else 0
def spotted (s : Bool) (k d l i : Nat) := ∃ n, n<l ∧ i%k=ray s k d n %k

noncomputable def regular (s : Bool) (k d l : Nat) (z a : α) : Word α :=
  by classical exact fun i => if spotted s k d l i then z else a

theorem regular_spot (ne : a≠z) :
    regular s k d l z a j=z ↔ spotted s k d l j := by
  classical
  simp [regular,ne]

theorem regular_binary (s : Bool) (k d l : Nat) (z a : α) (j : Nat) :
    regular s k d l z a j=z ∨ regular s k d l z a j=a := by
  classical
  simp only [regular]
  split <;> simp

theorem regular_cy (s : Bool) (k d l : Nat) (z a : α) :
    Cyclic k (regular s k d l z a) := by
  classical
  funext i
  simp [regular,spotted,rot]

theorem ray_residue (dk : d ∣ k) (s : Bool) (j : Nat) :
    ray s k d j % d=0 := by
  cases s
  · simp [ray]
  apply Nat.mod_eq_zero_of_dvd
  simp only [ray,if_true]
  by_cases lt : k<j*d
  · rw [Nat.sub_eq_zero_of_le (by omega)]; exact Nat.dvd_zero _
  exact Nat.dvd_sub dk (Nat.dvd_mul_left _ _)

theorem spotted_residue (dk : d ∣ k) (e : spotted s k d l i) : i%d=0 := by
  obtain ⟨j,_,g⟩ := e
  exact (lower_mod dk g).trans (ray_residue dk _ _)

theorem row_zero (lo : 0<l) (s : Bool) (d k : Nat) (z a : α) :
    regular s k d l z a 0=z := by
  classical
  have h : spotted s k d l 0 := ⟨0,lo,by cases s <;> simp [ray]⟩
  simp [regular,h]

theorem row_second (lo : 2≤l) (s : Bool) (d k : Nat) (z a : α) :
    regular s k d l z a (ray s k d 1)=z := by
  classical
  have h : spotted s k d l (ray s k d 1) := ⟨1,by omega,rfl⟩
  simp [regular,h]

theorem row_clear (dk : d ∣ k) (ne : i%d≠0) (s : Bool) (l : Nat) (z a : α) :
    regular s k d l z a i=a := by
  classical
  exact if_neg (fun h => ne (spotted_residue dk h))

theorem row_change (s : Bool) (k d l : Nat) (z a : α) :
    ∀ i, i%k ≠ ray s k d l %k →
      regular s k d l z a i = regular s k d (l+1) z a i := by
  classical
  intro i ne
  have eq : spotted s k d l i ↔ spotted s k d (l+1) i := by
    constructor
    · rintro ⟨n,lt,e⟩; exact ⟨n,by omega,e⟩
    rintro ⟨n,lt,e⟩
    have h : n≠l := by intro g; subst n; contradiction
    exact ⟨n,by omega,e⟩
  simp only [regular,eq]

theorem ray_bounds (_hd : 0<d) (lo : 0<l) (hi : l<m) (s : Bool) :
    d ≤ ray s (m*d) d l ∧ ray s (m*d) d l + d ≤ m*d := by
  have lower := Nat.mul_le_mul_right d lo
  have upper := Nat.mul_le_mul_right d hi
  rw [Nat.one_mul] at lower
  rw [Nat.succ_mul] at upper
  cases s <;> simp only [ray,Bool.false_eq_true,if_false,if_true] <;> omega

theorem flip_pos (hd : 0<d) (lo : n<l) (hi : l≤m) :
    ((l-1)*d + (m*d-n*d))%(m*d) = (l-1-n)*d := by
  have p := Nat.mul_le_mul_right d (show n≤l-1 by omega)
  have le := Nat.mul_le_mul_right d (show l-1≤m by omega)
  have lt := Nat.mul_lt_mul_of_pos_right (show l-1-n<m by omega) hd
  rw [show (l-1)*d+(m*d-n*d)=m*d+(l-1-n)*d by rw [Nat.sub_mul (l-1) n d]; omega,
    Nat.add_mod_left,Nat.mod_eq_of_lt lt]

theorem spotted_coord (hd : 0<d) (hi : l≤m) (s : Bool) (i : Nat) :
    spotted s (m*d) d l i ↔ ∃ u, u<l ∧ (frontier s d l+i)%(m*d)=u*d := by
  cases s with
  | false =>
    simp only [spotted,ray,frontier,Bool.false_eq_true,if_false,Nat.zero_add]
    exact exists_congr fun n => and_congr_right fun h =>
      by rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega : n<m) hd)]
  | true =>
    simp only [spotted,ray,frontier,if_true]
    constructor
    · rintro ⟨n,lt,eq⟩
      refine ⟨l-1-n,by omega,?_⟩
      rw [← Nat.add_mod_mod,eq,Nat.add_mod_mod,flip_pos hd lt hi]
    rintro ⟨u,lt,eq⟩
    refine ⟨l-1-u,by omega,?_⟩
    apply (add_both (Nat.mul_pos (by omega : 0<m) hd) ((l-1)*d) _ _).mp
    rw [eq,flip_pos hd (by omega : l-1-u<l) hi,show l-1-(l-1-u)=u by omega]

theorem regular_paint (hd : 0<d) (hi : l≤m) (s : Bool) (z a : α) :
    regular s (m*d) d l z a =
      rot (paint m d 0 l (const a) z) (frontier s d l) := by
  classical
  funext i
  have h : spotted s (m*d) d l i ↔
      ((frontier s d l+i)%(m*d))%d=0 ∧ ((frontier s d l+i)%(m*d))/d<l := by
    rw [spotted_coord hd hi]
    constructor
    · rintro ⟨u,lt,eq⟩
      rw [eq,Nat.mul_mod_left,Nat.mul_div_cancel _ hd]
      exact ⟨rfl,lt⟩
    rintro ⟨zero,lt⟩
    refine ⟨_,lt,?_⟩
    have e := Nat.div_add_mod' ((frontier s d l+i)%(m*d)) d
    rw [zero,Nat.add_zero] at e
    exact e.symm
  simp only [regular,rot,paint,canon,const,h]

theorem regular_row (hd : 1<d) (lo : 2≤l) (hi : l<m) (ne : a≠z) (s : Bool) :
    Row (m*d) d z a (regular s (m*d) d l z a) := by
  rw [regular_paint (by omega) (by omega)]
  exact (plain_row hd lo hi ne).turn hd (Nat.dvd_mul_left _ _)
    (md_gt (by omega) (by omega)) _

theorem regular_last (hd : 1<d) (hm : 1<m) (s : Bool) (z a : α) :
    regular s (m*d) d m z a=rot (seed d z a) (d-1) := by
  have hp : 0<d := by omega
  rw [regular_paint hp (Nat.le_refl m),paint_end (const_cyc _ _) hp (by omega) _ _ hp,
    paint_single hd]
  have cy := ((run_cyc d z a (d-1)).rotated (d-1))
  have e : frontier s d m %d=0 := by cases s <;> simp [frontier]
  exact (cy.reduce _).symm.trans (by rw [e,rot_zero]; rfl)

theorem regular_distinct (hd : 1<d) (u : 2≤l) (v : l<m) (w : 2≤n) (b : n<m)
    (ne : a≠z) (s : Bool)
    (eq : regular s (m*d) d l z a=rot (regular s (m*d) d n z a) j) : l=n := by
  have hp : 0<d := by omega
  rw [regular_paint hp (by omega : l≤m),regular_paint hp (by omega : n≤m),rot_add] at eq
  have diff : z≠const a 0 := Ne.symm ne
  rcases Nat.lt_trichotomy l n with lt|same|gt
  · have f := congrArg (fun x => rot x (m*d-(frontier s d n+j)%(m*d))) eq.symm
    simp only [(paint_cyc _ _ _ _ _ _).recover (Nat.mul_pos (by omega : 0<m) hp),
      rot_add] at f
    exact False.elim (bridge_internal hp (by omega : 0<l) lt b diff _ f)
  · exact same
  · have f := congrArg (fun x => rot x (m*d-frontier s d l%(m*d))) eq
    simp only [(paint_cyc _ _ _ _ _ _).recover (Nat.mul_pos (by omega : 0<m) hp),
      rot_add] at f
    exact False.elim (bridge_internal hp (by omega : 0<n) gt v diff _ f)
end

/-! ## The extra zero and the two auxiliary classes -/

section
variable {α : Type} {x y : Word α} {z a : α}
variable {m k d c h l r p j i : Nat} {s : Bool}

def patch (k : Nat) (x : Word α) (h : Nat) (z : α) : Word α :=
  fun i => if i%k=h%k then z else x i

theorem patch_cy (cy : Cyclic k x) (h : Nat) (z : α) : Cyclic k (patch k x h z) := by
  funext i
  simp only [rot,patch,Nat.add_mod_left]
  split
  · rfl
  · exact congrFun cy i

theorem patch_at (hk : 0<k) (x : Word α) (z : α) (i j : Nat) :
    rot (patch k x (i+j) z) j = patch k (rot x j) i z := by
  funext n
  simp only [rot,patch,show i+j=j+i by omega,add_both hk]

theorem patch_last (hk : 0<k) (cy : Cyclic k x) (j : Nat) (z : α) :
    replace k (rot x (j+1)) z = rot (patch k x j z) (j+1) := by
  apply agree hk (replace_cyc _ _ _) ((patch_cy cy _ _).rotated _)
  intro i hi
  by_cases endp : i=k-1
  · subst i
    rw [replace_end hk,end_rot (patch_cy cy _ _) hk]
    simp [patch]
  rw [replace_vertex _ _ _ i (by omega)]
  have e := link hk cy (patch_cy cy j z) (j:=j%k) (Nat.mod_lt _ hk)
    (fun n hn ne => by simp [patch,Nat.mod_eq_of_lt hn,ne]) i (by omega)
  rwa [← rot_add,← rot_add,cy.reduce,(patch_cy cy j z).reduce,rot_add,rot_add] at e

noncomputable def center (s : Bool) (k d l c : Nat) (z a : α) :=
  rot (regular s k d l z a) (k-c)

noncomputable def paired (s : Bool) (k d l c : Nat) (z a : α) :=
  patch k (center s k d l c z a) (1-c) z

noncomputable def triple (s : Bool) (k d l : Nat) (z a : α) :=
  patch k (patch k (center s k d l 1 z a) 0 z) 2 z

theorem center_cy (s : Bool) (k d l c : Nat) (z a : α) :
    Cyclic k (center s k d l c z a) := (regular_cy _ _ _ _ _ _).rotated _

theorem paired_cy (s : Bool) (k d l c : Nat) (z a : α) :
    Cyclic k (paired s k d l c z a) := patch_cy (center_cy _ _ _ _ _ _ _) _ _

theorem triple_cy (s : Bool) (k d l : Nat) (z a : α) :
    Cyclic k (triple s k d l z a) := patch_cy (patch_cy (center_cy _ _ _ _ _ _ _) _ _) _ _

theorem center_at (hc : c≤k) (s : Bool) (d l : Nat) (z a : α) (j : Nat) :
    center s k d l c z a (c+j) = regular s k d l z a j := by
  unfold center rot
  rw [show k-c+(c+j)=k+j by omega]
  exact congrFun (regular_cy _ _ _ _ _ _) _

theorem center_offset (hc : c≤1) (hk : 1<k) (s : Bool) (d l : Nat) (z a : α) :
    rot (center s k d l 1 z a) (1-c) = center s k d l c z a := by
  unfold center
  rw [rot_add,show k-1+(1-c)=k-c by omega]

theorem center_col (hd : c<d) (dk : d ∣ k) (lt : d<k) (ne : a≠z)
    (f : center s k d l c z a i=z) : i%d=c := by
  have e := spotted_residue dk ((regular_spot ne).mp f)
  have g : (k-c+c)%d=0 := by rw [Nat.sub_add_cancel (by omega : c≤k),Nat.mod_eq_zero_of_dvd dk]
  rw [← Nat.mod_eq_of_lt hd]
  exact (add_both (by omega : 0<d) (k-c) _ _).mp (e.trans g.symm)

theorem center_other (lo : 2≤l) (hc : c≤k) (size : d<k) (s : Bool) (z a : α) :
    center s k d l c z a (c+d)=z ∨ center s k d l c z a (c+k-d)=z := by
  have e := row_second lo s d k z a
  cases s with
  | false => left; rw [center_at hc]; simpa [ray] using e
  | true =>
    by_cases lt : d≤k
    · right
      rw [show c+k-d=c+(k-d) by omega,center_at hc]
      simpa [ray] using e
    exact False.elim (by omega)

theorem paired_cluster (hd : 5≤d) (odd : d%2=1) (dk : d ∣ k) (lt : d<k)
    (hc : c≤1) (lo : 2≤l) (ne : a≠z) (s : Bool) :
    Cluster k d c 1 z (paired s k d l c z a) := by
  have bypass : ∀ i, center s k d l c z a i=z → paired s k d l c z a i=z := by
    intro i e
    simp [paired,patch,e]
  refine ⟨hd,odd,dk,lt,hc,by decide,?_,?_,?_,paired_cy _ _ _ _ _ _ _⟩
  · intro i small
    by_cases eq : i=c
    · subst i
      apply bypass
      have e := center_at (by omega : c≤k) s d l z a 0
      rw [Nat.add_zero] at e
      exact e.trans (row_zero (by omega) _ _ _ _ _)
    simp [paired,patch,show i=1-c by omega]
  · intro i e
    unfold paired patch at e
    split at e
    next eq => left; rw [eq,Nat.mod_eq_of_lt (by omega : 1-c<k)]; omega
    next => exact Or.inr (center_col (by omega) dk lt ne e)
  · exact (center_other lo (by omega : c≤k) lt s z a).imp (bypass _) (bypass _)

theorem triple_cluster (hd : 5≤d) (odd : d%2=1) (dk : d ∣ k) (lt : d<k)
    (lo : 2≤l) (ne : a≠z) (s : Bool) :
    Cluster k d 1 2 z (triple s k d l z a) := by
  have bypass : ∀ i, center s k d l 1 z a i=z → triple s k d l z a i=z := by
    intro i e
    simp [triple,patch,e]
  refine ⟨hd,odd,dk,lt,by decide,by decide,?_,?_,?_,triple_cy _ _ _ _ _ _⟩
  · intro i small
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · simp [triple,patch]
    · apply bypass
      exact (center_at (by omega : 1≤k) s d l z a 0).trans (row_zero (by omega) _ _ _ _ _)
    · simp [triple,patch]
  · intro i e
    unfold triple patch at e
    split at e
    next eq => left; rw [eq,Nat.mod_eq_of_lt (by omega : 2<k)]; omega
    next =>
      split at e
      next eq => left; rw [eq,Nat.zero_mod]; omega
      next => exact Or.inr (center_col (by omega) dk lt ne e)
  · exact (center_other lo (by omega : 1≤k) lt s z a).imp (bypass _) (bypass _)

theorem paired_binary (s : Bool) (k d l c : Nat) (z a : α) (i : Nat) :
    paired s k d l c z a i=z ∨ paired s k d l c z a i=a := by
  unfold paired patch
  split
  · exact Or.inl rfl
  exact regular_binary _ _ _ _ _ _ _

theorem pair_erase (hd : 1<d) (dk : d ∣ k) (lt : d<k)
    (hc : c≤1) (ne : a≠z) (s : Bool) (l i : Nat) :
    center s k d l c z a i = if i%k=1-c then a else paired s k d l c z a i := by
  have hh : 1-c<k := by omega
  simp only [paired,patch,Nat.mod_eq_of_lt hh]
  split
  next hit =>
    rcases regular_binary s k d l z a (k-c+i) with hz|ha
    · have f := center_col (s:=s) (l:=l) (by omega : c<d) dk lt ne hz
      have e := lower_mod dk (hit.trans (Nat.mod_eq_of_lt hh).symm)
      rw [Nat.mod_eq_of_lt (by omega : 1-c<d)] at e
      omega
    exact ha
  next => simp
end

/-! ## Each class identifies its divisor -/

section
variable {α : Type} {z a : α} {x y v : Word α}
variable {d e k c p l u j : Nat} {s : Bool}

def Turn (x y : Word α) := ∃ i, y=rot x i

theorem Turn.id (x : Word α) : Turn x x := ⟨0,(rot_zero _).symm⟩
theorem Turn.then_rot (h : Turn x y) (i : Nat) : Turn x (rot y i) := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨_,rot_add ..⟩

theorem Turn.compare (cx : Cyclic k x) (hk : 0<k) (h : Turn x v) (g : Turn y v) :
    ∃ j, x=rot y j := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,eq⟩ := g
  exact ⟨_,(cx.recover hk i).symm.trans
    ((congrArg (fun w => rot w (k-i%k)) eq).trans (rot_add ..))⟩

theorem Turn.pull {P : Word α → Prop} (hk : 0<k) (cy : Cyclic k x)
    (move : ∀ {v}, P v → ∀ i, P (rot v i)) (h : Turn x y) (g : P y) : P x := by
  obtain ⟨i,rfl⟩ := h
  have a := move g (k-i%k)
  rwa [cy.recover hk i] at a

def Simple (k : Nat) (x : Word α) :=
  AtMostTwo k 1 x ∧ (Cyclic 1 x ∨ Least x k)

theorem Simple.turn (hk : 0<k) (h : Simple k x) (j : Nat) : Simple k (rot x j) :=
  ⟨h.1.turn hk j,h.2.imp (fun f => f.rotated _) (fun f => f.rotated _)⟩

theorem Simple.no_group (h : Simple k x) (g : Ordinary k d z a x)
    (hd : 1<d) (lt : d<k) (dk : d ∣ k) : False := by
  rcases h.2 with cy|l
  · obtain ⟨_,_,all,pack,_⟩ := g
    rcases pack with m|⟨full,_⟩
    · exact (all _ m).2.2 _ (by decide) hd cy
    exact full.2.2 1 (by decide) (by omega) cy
  exact g.small dk lt l _ (by decide) hd h.1

/-- The data that identify one scheduled branch. Direction true means
    the step is negative. -/
structure Branch (k : Nat) where
  d : Nat
  s : Bool
  c : Nat
  lo : 1<d
  lt : d<k
  dk : d ∣ k
  side : c≤1

def ExtraGroup (d : Nat) := 5≤d ∧ d%2=1

namespace Branch
variable {b g : Branch k}

def m (b : Branch k) := k/b.d

theorem size (b : Branch k) : b.m*b.d=k := Nat.div_mul_cancel b.dk
theorem wide (b : Branch k) : 1<b.m := by
  have t := b.size
  have := b.lt
  by_cases small : b.m=0
  · rw [small,Nat.zero_mul] at t; omega
  by_cases one : b.m=1
  · rw [one,Nat.one_mul] at t; omega
  omega
theorem long (b : Branch k) : b.d+b.d≤k := strict_half b.dk b.lt
theorem pos (b : Branch k) : 0<k := by have := b.lo; have := b.lt; omega

theorem row (b : Branch k) (ne : a≠z) (lo : 2≤l) (hi : l<b.m) :
    Row k b.d z a (regular b.s k b.d l z a) := by
  have h := regular_row b.lo lo hi ne b.s
  rwa [b.size] at h

theorem last (b : Branch k) (z a : α) :
    regular b.s k b.d b.m z a = rot (seed b.d z a) (b.d-1) := by
  have h := regular_last b.lo b.wide b.s z a
  rwa [b.size] at h

theorem root (b : Branch k) (ne : a≠z) : Least (seed b.d z a) b.d := by
  have := b.lo
  exact run_least ne (by omega) (by omega)

theorem regular_id (b : Branch k) (ne : a≠z)
    (lo : 2≤l) (hi : l<b.m) (lo' : 2≤u) (hi' : u<b.m)
    (eq : regular b.s k b.d l z a = rot (regular b.s k b.d u z a) j) : l=u := by
  apply regular_distinct b.lo lo hi lo' hi' ne b.s (j:=j)
  rwa [b.size]

theorem pair_full (b : Branch k) (ne : a≠z) (extra : ExtraGroup b.d)
    (hc : c≤1) (lo : 2≤l) : Cluster k b.d c 1 z (paired b.s k b.d l c z a) :=
  paired_cluster extra.1 extra.2 b.dk b.lt hc lo ne b.s

theorem pair_forbid (b : Branch k) (ne : a≠z) (extra : ExtraGroup b.d)
    (hc : c≤1) (lo : 2≤l) (hi : l≤b.m) (g : Branch k) :
    ¬Ordinary k g.d z a (paired b.s k b.d l c z a) := by
  intro group
  refine group.no_pair g.lo g.lt g.dk (b.pair_full ne extra hc lo)
    (paired_binary _ _ _ _ _ _ _) (pair_erase b.lo b.dk b.lt hc ne b.s l) ?_
  by_cases lastEdge : l=b.m
  · subst l
    right
    unfold center
    rw [b.last,rot_add]
    exact ⟨(b.root ne).rotated _,_,rfl⟩
  exact Or.inl ((b.row ne lo (by omega)).full.rotated _)

/-- Membership in one ordinary group or its incoming connector. -/
inductive Uses (b : Branch k) (z a : α) (x : Word α) : Prop where
  | group : Ordinary k b.d z a x → Uses b z a x
  | plain : ¬ExtraGroup b.d → Row k b.d z a x → Uses b z a x
  | pair {l} : ExtraGroup b.d → 2≤l → l≤b.m →
      Turn (paired b.s k b.d l b.c z a) x → Uses b z a x

theorem Uses.rotate (h : Uses b z a x) (i : Nat) : Uses b z a (rot x i) := by
  cases h with
  | group ord => exact .group (ord.turn b.lo b.dk b.lt _)
  | plain e f => exact .plain e (f.turn b.lo b.dk b.lt _)
  | pair e lo hi t => exact .pair e lo hi (t.then_rot _)

theorem Uses.not_simple (h : Uses b z a x) (ne : a≠z) (g : Simple k x) : False := by
  cases h with
  | group ord => exact g.no_group ord b.lo b.lt b.dk
  | plain _ f => exact f.small _ (by decide) b.lo g.1
  | pair e lo hi t =>
    have q := b.pair_full ne e b.side lo
    exact q.not_run (by decide) (t.pull (P:=Simple k) b.pos q.cy (fun h => h.turn b.pos) g).1

theorem pair_rows (b : Branch k) (ne : a≠z) (extra : ExtraGroup b.d)
    (hc : c≤1) (lo : 2≤l) (t : Turn (paired b.s k b.d l c z a) x)
    (iso : Isolated z x) : False := by
  have first := b.pair_full ne extra hc lo
  have h := t.pull (P:=Isolated z) b.pos first.cy (fun h => h.turn) iso
  exact h 0 (first.start 0 (by decide)) (first.start 1 (by decide))

theorem pair_groups (b : Branch k) (ne : a≠z) (extra : ExtraGroup b.d)
    (hc : c≤1) (lo : 2≤l) (hi : l≤b.m) (t : Turn (paired b.s k b.d l c z a) x)
    (g : Branch k) (ord : Ordinary k g.d z a x) : False :=
  b.pair_forbid ne extra hc lo hi g (t.pull (P:=Ordinary k g.d z a)
    b.pos (paired_cy _ _ _ _ _ _ _) (fun h => h.turn g.lo g.dk g.lt) ord)

theorem Uses.identify (ne : a≠z) (h : Uses b z a x) (e : Uses g z a x) :
    b.d=g.d := by
  have bp := Nat.zero_lt_of_lt b.lo
  have gp := Nat.zero_lt_of_lt g.lo
  cases h with
  | group o =>
    cases e with
    | group f => exact o.distinct f b.lo g.lo b.dk g.dk b.lt g.lt
    | plain _ f => exact False.elim (f.no_group o gp bp b.dk b.lt)
    | pair ex l u t => exact False.elim (g.pair_groups ne ex g.side l u t b o)
  | plain _ o =>
    cases e with
    | group f => exact False.elim (o.no_group f bp gp g.dk g.lt)
    | plain _ f => exact o.distinct f bp gp
    | pair ex l u t => exact False.elim (g.pair_rows ne ex g.side l t o.alone)
  | pair ex l u t =>
    cases e with
    | group f => exact False.elim (b.pair_groups ne ex b.side l u t g f)
    | plain _ f => exact False.elim (b.pair_rows ne ex b.side l t f.alone)
    | pair ex' l' _ t' =>
      obtain ⟨j,eq⟩ := t.compare (paired_cy _ _ _ _ _ _ _) b.pos t'
      exact ((b.pair_full ne ex b.side l).identify (g.pair_full ne ex' g.side l') eq).1

end Branch
end

/-! ## Sources of edges and reserved classes -/

section
variable {α : Type} {z a : α} {x y v : Word α}
variable {k d e l c n : Nat} {s : Bool}

theorem Cluster.no_row (h : Cluster k d c 2 z x) (g : Row k e z a x) : False :=
  g.alone 0 (h.start 0 (by decide)) (h.start 1 (by decide))

theorem Cluster.no_use (h : Cluster k d c 2 z x) (ne : a≠z)
    {b : Branch k} (g : b.Uses z a x) : False := by
  cases g with
  | group f => exact f.no_triple b.lo b.lt b.dk h
  | plain _ row => exact h.no_row row
  | pair extra lo _ t =>
    obtain ⟨j,eq⟩ := t
    exact (b.pair_full ne extra b.side lo).pair_triple h eq

/-- Each divisor appears once in the schedule. -/
def Unique (bs : List (Branch k)) :=
  ∀ b ∈ bs, ∀ g ∈ bs, b.d=g.d → b=g

def Footprint (bs : List (Branch k)) (z a : α) (x : Word α) :=
  Simple k x ∨ ∃ b ∈ bs, Branch.Uses b z a x

theorem Footprint.turn {bs : List (Branch k)} (hk : 0<k) (h : Footprint bs z a x) (i : Nat) :
    Footprint bs z a (rot x i) := by
  rcases h with g|⟨b,mem,f⟩
  · exact Or.inl (g.turn hk i)
  exact Or.inr ⟨b,mem,f.rotate i⟩

/-- A reservation is indexed by its original branch and the number of
    occupied positions in its regular zero column. -/
structure Ticket (bs : List (Branch k)) where
  b : Branch k
  mem : b ∈ bs
  extra : ExtraGroup b.d
  l : Nat
  lo : 2≤l
  hi : l<b.m

namespace Ticket
variable {bs : List (Branch k)} (t : Ticket bs)

def h := 2*(1-t.b.c)
def other := 2*t.b.c
noncomputable def R (z a : α) := center t.b.s k t.b.d t.l 1 z a
noncomputable def B (z a : α) := patch k (t.R z a) t.other z
noncomputable def D (z a : α) := patch k (t.B z a) t.h z

include t in
theorem size : 5≤k := by have := t.extra.1; have := t.b.lt; omega
theorem bound : t.h<k ∧ t.other<k := by
  have := t.b.side
  have := t.size
  unfold h other
  omega

theorem regular (ne : a≠z) : Row k t.b.d z a (t.R z a) :=
  (t.b.row ne t.lo t.hi).turn t.b.lo t.b.dk t.b.lt _

theorem marked_side (z a : α) :
    rot (t.B z a) t.b.c = paired t.b.s k t.b.d t.l (1-t.b.c) z a := by
  have hc := t.b.side
  have hk := t.size
  unfold B other R paired
  rw [show 2*t.b.c=t.b.c+t.b.c by omega,patch_at (by omega : 0<k),
    show 1-(1-t.b.c)=t.b.c by omega]
  have eq := center_offset (by omega : 1-t.b.c≤1) (by omega : 1<k) t.b.s t.b.d t.l z a
  rw [show 1-(1-t.b.c)=t.b.c by omega] at eq
  rw [eq]

theorem Bcy (z a : α) : Cyclic k (t.B z a) := patch_cy (center_cy ..) _ _

theorem side_turn (z a : α) :
    Turn (paired t.b.s k t.b.d t.l (1-t.b.c) z a) (t.B z a) := by
  rw [← t.marked_side z a]
  exact ⟨_,((t.Bcy z a).recover t.b.pos t.b.c).symm⟩

theorem full_B (ne : a≠z) : Least (t.B z a) k := by
  have f := (t.b.pair_full ne t.extra (by omega : 1-t.b.c≤1) t.lo).primitive (by decide)
  obtain ⟨j,e⟩ := t.side_turn z a
  rw [e]
  exact f.rotated _

theorem triple_shape (ne : a≠z) : Cluster k t.b.d 1 2 z (t.D z a) := by
  have eq : t.D z a = triple t.b.s k t.b.d t.l z a := by
    have := t.b.side
    unfold D B h other triple R
    rcases (by omega : t.b.c=0 ∨ t.b.c=1) with side|side
    · rw [side]
    · rw [side]
      funext i
      by_cases a : i%k=0 <;> by_cases b : i%k=2%k <;> simp [patch,a,b]
  rw [eq]
  exact triple_cluster t.extra.1 t.extra.2 t.b.dk t.b.lt t.lo ne _

theorem no_R (ne : a≠z) : ¬Footprint bs z a (t.R z a) := by
  have row := t.regular ne
  rintro (f|⟨b,mb,used⟩)
  · exact row.small 1 (by decide) t.b.lo f.1
  cases used with
  | group g =>
    exact row.no_group g (by have := t.b.lo; omega)
      (by have := b.lo; omega) b.dk b.lt
  | plain no r =>
    have e := row.distinct r (by have := t.b.lo; omega) (by have := b.lo; omega)
    exact no (e ▸ t.extra)
  | pair ex lo _ turn => exact b.pair_rows ne ex b.side lo turn row.alone

theorem no_B (ne : a≠z) (uniq : Unique bs) : ¬Footprint bs z a (t.B z a) := by
  have duo := t.b.pair_full ne t.extra (by omega : 1-t.b.c≤1) t.lo
  have turn := t.side_turn z a
  rintro (f|⟨b,mb,used⟩)
  · exact duo.not_run (by decide)
      (turn.pull (P:=Simple k) t.b.pos duo.cy (fun g => g.turn t.b.pos) f).1
  cases used with
  | group g =>
    exact t.b.pair_groups ne t.extra (by omega : 1-t.b.c≤1) t.lo
      (Nat.le_of_lt t.hi) turn b g
  | plain _ r => exact t.b.pair_rows ne t.extra (by omega : 1-t.b.c≤1) t.lo turn r.alone
  | pair ex lo _ e =>
    obtain ⟨_,eq⟩ := turn.compare duo.cy t.b.pos e
    obtain ⟨de,same,_⟩ := duo.identify (b.pair_full ne ex b.side lo) eq
    have id := uniq t.b t.mem b mb de
    rw [← id] at same
    omega

theorem no_D (ne : a≠z) : ¬Footprint bs z a (t.D z a) := by
  have g := t.triple_shape ne
  rintro (f|⟨b,_,uses⟩)
  · exact g.not_run (by decide) f.1
  exact g.no_use ne uses

end Ticket
end

/-! ## Compatibility of the reserved rotations -/

section
variable {α : Type} {z a : α} {x y : Word α}
variable {k i j p r b : Nat} {bs : List (Branch k)}

def Ban (bs : List (Branch k)) (z a : α) (x : Word α) :=
  ∃ t : Ticket bs, x=rot (t.R z a) t.h ∨ x=rot (t.B z a) t.h

theorem Ticket.R_match (ne : a≠z) (uniq : Unique bs) (t u : Ticket bs)
    (eq : rot (t.R z a) j = rot (u.R z a) u.h) : j%k=t.h := by
  have f := t.regular ne
  have g := u.regular ne
  have tj := f.turn t.b.lo t.b.dk t.b.lt j
  rw [eq] at tj
  have de := tj.distinct (g.turn u.b.lo u.b.dk u.b.lt _)
    (by have := t.b.lo; omega) (by have := u.b.lo; omega)
  have id := uniq t.b t.mem u.b u.mem de
  have l : t.l=u.l := by
    have hu := u.hi
    unfold Ticket.R center at eq
    rw [rot_add,rot_add,← id] at eq
    rw [← id] at hu
    obtain ⟨_,e⟩ := Turn.compare (regular_cy _ k _ _ _ _) t.b.pos
      ⟨_,rfl⟩ ⟨_,eq⟩
    exact t.b.regular_id ne t.lo t.hi u.lo hu e
  have same : t=u := by
    cases t
    cases u
    simp only at id l
    congr
  subst u
  exact (f.full.coordinates eq).trans (Nat.mod_eq_of_lt t.bound.1)

theorem Ticket.B_match (ne : a≠z) (uniq : Unique bs) (t u : Ticket bs)
    (eq : rot (t.B z a) j = rot (u.B z a) u.h) : j%k=t.h := by
  have g := t.b.pair_full ne t.extra (by omega : 1-t.b.c≤1) t.lo
  have f := u.b.pair_full ne u.extra (by omega : 1-u.b.c≤1) u.lo
  have e := (t.side_turn z a).then_rot j
  rw [eq] at e
  obtain ⟨_,matchEq⟩ := e.compare g.cy t.b.pos ((u.side_turn z a).then_rot u.h)
  obtain ⟨de,_,words,_⟩ := g.identify f matchEq
  have id := uniq t.b t.mem u.b u.mem de
  rw [← t.marked_side z a,← u.marked_side z a] at words
  have positions : t.b.c=u.b.c := congrArg Branch.c id
  rw [← positions] at words
  have same : t.B z a = u.B z a := by
    exact ((t.Bcy z a).recover t.b.pos t.b.c).symm.trans
      ((congrArg (fun x => rot x (k-t.b.c%k)) words).trans ((u.Bcy z a).recover t.b.pos _))
  rw [← same,show u.h=t.h by unfold Ticket.h; rw [positions]] at eq
  exact ((t.full_B ne).coordinates eq).trans (Nat.mod_eq_of_lt t.bound.1)

theorem Ticket.forbid_cross (ne : a≠z) (t u : Ticket bs) :
    rot (t.R z a) i ≠ rot (u.B z a) j := by
  intro e
  have h := (t.regular ne).alone.turn i
  rw [e] at h
  exact u.b.pair_rows ne u.extra (by omega : 1-u.b.c≤1) u.lo
    ((u.side_turn z a).then_rot j) h

theorem Ticket.R_idx (ne : a≠z) (uniq : Unique bs) (t : Ticket bs)
    (h : Ban bs z a (rot (t.R z a) i)) : i%k=t.h := by
  obtain ⟨u,e|e⟩ := h
  · exact t.R_match ne uniq u e
  · exact False.elim (t.forbid_cross ne u e)

theorem Ticket.B_idx (ne : a≠z) (uniq : Unique bs) (t : Ticket bs)
    (h : Ban bs z a (rot (t.B z a) i)) : i%k=t.h := by
  obtain ⟨u,e|e⟩ := h
  · exact False.elim (u.forbid_cross ne t e.symm)
  · exact t.B_match ne uniq u e

theorem Ticket.blank (ne : a≠z) (t : Ticket bs) (index : i=t.h ∨ i=t.other) :
    t.R z a i=a := by
  have f := t.extra.1
  have side := t.b.side
  have lt := t.b.lt
  unfold Ticket.h Ticket.other at index
  rcases regular_binary t.b.s k t.b.d t.l z a (k-1+i) with e|e
  · have col := center_col (k:=k) (s:=t.b.s) (l:=t.l) (i:=i)
      (by omega : 1<t.b.d) t.b.dk t.b.lt ne e
    rw [Nat.mod_eq_of_lt (by omega : i<t.b.d)] at col
    omega
  exact e

theorem Ticket.blank_B (ne : a≠z) (t : Ticket bs) : t.B z a t.h=a := by
  have e := t.b.side
  have lt := t.bound
  unfold B patch
  rw [Nat.mod_eq_of_lt lt.1,Nat.mod_eq_of_lt lt.2,
    if_neg (by unfold h other; omega : t.h≠t.other)]
  exact t.blank ne (Or.inl rfl)

/-- A prescription is specified at the level of an entire rotation class.
    Moving to an actual occurrence rotates its deleted slot and its one
    forbidden mark together. -/
theorem prescribed {s : Walk α} {F : Word α → Prop}
    (hk : 0<k) (_cx : Cyclic k x) (cy : Cyclic k y)
    (eq : rot x r = rot y p)
    (unique : ∀ i, F (rot y i) → i%k=p)
    (nz : y b ≠ z) (miss : ∀ i, rot (patch k y b z) i ∉ s)
    (pass : p=b ∨ F (rot (patch k y b z) p)) :
    ∃ i, let v := rot x i
         let u := replace k v z
         v (k-1) ≠ z ∧ u ∉ s ∧
          ∀ i, i < k → F (rot v i) → u i=z ∨ F (rot u i) := by
  let t := r+(k-p%k)
  have aligned : rot x t=y := by unfold t; rw [← rot_add,eq,cy.recover hk p]
  refine ⟨t+(b+1),?_⟩
  dsimp only
  rw [← rot_add,aligned,patch_last hk cy,end_rot cy hk]
  refine ⟨nz,miss _,?_⟩
  intro i _ bad
  rw [rot_add] at bad
  have h := unique _ bad
  have cp := patch_cy cy b z
  rcases pass with same|ok
  · left
    unfold rot
    rw [← cp.coord,h,same]
    simp [patch]
  right
  rwa [rot_add,← cp.reduce,h]

theorem reservations {s : Walk α} (hk : 0<k) (ne : a≠z)
    (uniq : Unique bs) (used : ∀ x ∈ s, Footprint bs z a x) :
    Reservations k z s (Ban bs z a) := by
  constructor
  · intro x hx i bad
    have f := (used x hx).turn hk i
    obtain ⟨t,e|e⟩ := bad
    · rw [e] at f
      exact t.no_R ne (Turn.pull (P:=Footprint bs z a) hk (t.regular ne).full.2.1
        (fun g => g.turn hk) ⟨_,rfl⟩ f)
    rw [e] at f
    exact t.no_B ne uniq (Turn.pull (P:=Footprint bs z a) hk (t.Bcy z a)
      (fun g => g.turn hk) ⟨_,rfl⟩ f)
  intro x cy act
  obtain ⟨r,t,e|e⟩ := act
  · refine prescribed (b:=t.other) hk cy (t.regular ne).full.2.1 e
      (fun _ => t.R_idx ne uniq) (by rw [t.blank ne (Or.inr rfl)]; exact ne)
      ?_ (Or.inr ⟨t,Or.inr rfl⟩)
    intro i m
    exact t.no_B ne uniq (Turn.pull (P:=Footprint bs z a) hk (t.Bcy z a)
      (fun g => g.turn hk) ⟨i,rfl⟩ (used _ m))
  · refine prescribed (b:=t.h) hk cy (t.Bcy z a) e
      (fun _ => t.B_idx ne uniq) (by rw [t.blank_B ne]; exact ne) ?_ (Or.inl rfl)
    intro i m
    exact t.no_D ne (Turn.pull (P:=Footprint bs z a) hk (t.triple_shape ne).cy
      (fun g => g.turn hk) ⟨i,rfl⟩ (used _ m))

theorem Ticket.backup (t : Ticket bs) (z a : α)
    (hit : (j+offset k i)%k = 1-t.b.c) :
    ReservedBackup k (Ban bs z a) i (rot (paired t.b.s k t.b.d t.l t.b.c z a) j) := by
  let v := center t.b.s k t.b.d t.l t.b.c z a
  have hk := t.b.pos
  have bound := t.size
  have cy := center_cy t.b.s k t.b.d t.l t.b.c z a
  refine ⟨rot v j,cy.rotated _,⟨t,Or.inl ?_⟩,?_⟩
  · rw [rot_add,← cy.reduce,hit,← center_offset t.b.side (by omega : 1<k) t.b.s t.b.d t.l z a,
      rot_add,show 1-t.b.c+(1-t.b.c)=t.h by unfold h; omega]
    rfl
  intro r lt diff
  have miss : (j+r)%k ≠ (1-t.b.c)%k := by
    intro e
    rw [Nat.mod_eq_of_lt (by omega : 1-t.b.c<k)] at e
    have f := (add_both hk j r (offset k i)).mp (e.trans hit.symm)
    rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (offset_spec hk _).1] at f
    contradiction
  unfold rot paired patch
  rw [if_neg miss]
end

/-! ## Absolute step numbers and local recovery conditions -/

section
variable {α : Type} {x y : Word α} {z a : α}
variable {k i j d p n r l m c w : Nat} {s u t : Walk α}

def phase (k i p : Nat) := (i+offset k p)%k

theorem phase_tick (hk : 0<k) (i p n : Nat) : phase k (i+n) (p+n)=phase k i p := by
  unfold phase
  rw [Nat.add_assoc,← Nat.add_mod_mod,offset_move hk]

theorem phase_skip (hk : 0<k) (i p n : Nat) : (phase k i (p+n)+n)%k=phase k i p := by
  unfold phase
  rw [Nat.mod_add_mod,show i+offset k (p+n)+n=i+(n+offset k (p+n)) by omega,
    ← Nat.add_mod_mod,offset_move hk]

theorem phase_relocate (h : i%k=j%k) (p : Nat) : phase k i p=phase k j p :=
  plus_mod h _

theorem phase_dvd (hk : 0<k) (dk : d ∣ k) (dn : d ∣ n) (i p : Nat) :
    phase k i (p+n) % d = phase k i p % d := by
  rw [← phase_skip hk i p n,Nat.mod_mod_of_dvd _ dk,Nat.add_mod _ n d,
    Nat.mod_eq_zero_of_dvd dn,Nat.add_zero,Nat.mod_mod]

theorem phase_zero (hk : 0<k) (i p : Nat) :
    offset k p=0 ↔ phase k i p = i%k := by
  unfold phase
  constructor
  · intro e; rw [e,Nat.add_zero]
  intro e
  have g := (add_both hk i _ 0).mp (by simpa using e : (i+offset k p)%k=(i+0)%k)
  rwa [Nat.mod_eq_of_lt (offset_spec hk _).1,Nat.zero_mod] at g

theorem phase_mark (cy : Cyclic k x) (i p : Nat) :
    rot x i (offset k p) = x (phase k i p) :=
  (cy.coord _).symm

theorem phase_phase (hk : 0<k) (i p n : Nat) (h : phase k i (p+n)=phase k i p) : k ∣ n := by
  have f := phase_skip hk i p n
  rw [h] at f
  have g := (add_both hk (phase k i p) n 0).mp (f.trans
    (by rw [Nat.add_zero]; unfold phase; rw [Nat.mod_mod]))
  rw [Nat.zero_mod] at g
  exact Nat.dvd_of_mod_eq_zero g

/-- A local occurrence in a fragment has its absolute position in t. -/
def Trace (p : Nat) (s t : Walk α) :=
  ∀ ⦃i x⦄, At s i x → At t (p+i) x

theorem Trace.self (t : Walk α) : Trace 0 t t := fun _ _ m => by simpa

theorem Trace.left (h : Trace p (s++u) t) : Trace p s t := fun _ _ a => h (a.front _)

theorem Trace.right (h : Trace p (s++u) t) : Trace (p+s.length) u t := by
  intro i x a
  rw [Nat.add_assoc]
  exact h (a.back _)

theorem Trace.trans (h : Trace i s u) (g : Trace p u t) : Trace (p+i) s t := by
  intro j x m
  rw [Nat.add_assoc]
  exact g (h m)

def Checked (k : Nat) (z a : α) (F : Word α → Prop) (s : Walk α) (i : Nat) (x : Word α) :=
  (x (k-1)=z → offset k i+1<k → x (offset k i)=z → x≠const z →
    (∀ r, r<k → x r=z ∨ x r=a) ∧
      (x 0=z → (∀ r, 0<r → r+1<k → x r=a) ∨ Extra k z x)) ∧
  (offset k i+1<k → (∀ r, r≤offset k i → x r=z) →
    x=const z ∨
    (∀ r, 1≤r → r<k → x r=a) ∨
    (x 1≠z ∧ HeadBackup k s x) ∨
    ((∀ r, 2≤r → r<k → x r=a) ∧ (offset k i=0 → HeadBackup k s x)) ∨
    ReservedBackup k F i x ∨ EndBackup k z s i x)

def Clean (k : Nat) (z a : α) (F : Word α → Prop) (p : Nat) (t : Walk α) :=
  ∀ s, Trace p t s → ∀ i x, At t i x → Checked k z a F s (p+i) x

variable {F : Word α → Prop}

theorem Checked.lit (h : x (offset k i) ≠ z) : Checked k z a F s i x :=
  ⟨fun _ _ e => False.elim (h e),fun _ e => False.elim (h (e _ (Nat.le_refl _)))⟩

theorem Checked.binary (h : ∀ r, r<k → x r=z ∨ x r=a) (first : x 0≠z) :
    Checked k z a F s i x :=
  ⟨fun _ _ _ _ => ⟨h,fun e => False.elim (first e)⟩,
    fun _ e => False.elim (first (e _ (Nat.zero_le _)))⟩

theorem Checked.loop (k i : Nat) (z a : α) (F : Word α → Prop) (s : Walk α) :
    Checked k z a F s i (const z) :=
  ⟨fun _ _ _ e => False.elim (e rfl),fun _ _ => Or.inl rfl⟩

theorem Clean.append (g : Clean k z a F p s) (h : Clean k z a F (p+s.length) t) :
    Clean k z a F p (s++t) := by
  intro u tr i x m
  rcases m.append with m|⟨j,rfl,pos⟩
  · exact g _ tr.left _ _ m
  rw [← Nat.add_assoc]
  exact h _ tr.right _ _ pos

theorem Clean.barriers (h : Clean k z a F 0 s) : Barriers k z a s := by
  intro i x m
  simpa only [Nat.zero_add] using (h s (Trace.self s) i x m).1

theorem Clean.cases (h : Clean k z a F 0 s) : Cases k z a F s := by
  intro i x m
  simpa only [Nat.zero_add] using (h s (Trace.self s) i x m).2

theorem Guarded (h : ∀ i x, At s i x → x (offset k (p+i)) ≠ z) : Clean k z a F p s :=
  fun _ _ _ _ m => Checked.lit (h _ _ m)
end

/-! ## Closed insertions before specified steps -/

section
variable {α : Type} {x y : Word α} {k n i j p : Nat} {t u : Walk α}

abbrev Slots (α : Type) := Nat → Walk α

/-- Children, if any, run before their parent step. -/
def weave (x : Word α) (f : Slots α) : Nat → Walk α
  | 0 => []
  | n+1 => weave x f n ++ (f n ++ [rot x n])

def cargo (f : Slots α) (n : Nat) := (List.range n).flatMap f
def waitFor (f : Slots α) (n : Nat) := (cargo f n).length
variable {f : Slots α}

@[simp] theorem cargo_zero (f : Slots α) : cargo f 0=[] := rfl
@[simp] theorem cargo_succ (f : Slots α) (n : Nat) :
    cargo f (n+1)=cargo f n ++ f n := by simp [cargo,List.range_succ]
@[simp] theorem wait_zero (f : Slots α) : waitFor f 0=0 := rfl
@[simp] theorem wait_succ (f : Slots α) (n : Nat) :
    waitFor f (n+1)=waitFor f n+(f n).length := by simp only [waitFor,cargo_succ,List.length_append]

theorem weave_perm (x : Word α) (f : Slots α) (n : Nat) :
    (weave x f n).Perm (cargo f n ++ ring x n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have eq : ring x (n+1) = ring x n ++ [rot x n] := by simp [ring,List.range_succ]
    rw [weave,cargo_succ,eq,← List.append_assoc,← List.append_assoc]
    apply List.Perm.append_right
    apply (ih.append_right _).trans
    rw [List.append_assoc,List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

theorem weave_size (x : Word α) (f : Slots α) (n : Nat) :
    (weave x f n).length=n+waitFor f n := by
  rw [(weave_perm x f n).length_eq,List.length_append,ring_len,Nat.add_comm]; rfl

theorem weave_mem : y ∈ weave x f n ↔ (∃ i, i<n ∧ y ∈ f i) ∨ y ∈ ring x n := by
  rw [(weave_perm x f n).mem_iff,List.mem_append]
  simp [cargo]

theorem weave_path (x : Word α) (n : Nat)
    (paths : ∀ i, i<n → Path k (rot x i) (f i) (rot x i)) :
    Path k x (weave x f n) (rot x n) := by
  induction n with
  | zero => rw [rot_zero]; exact vertex.refl _ _
  | succ n ih =>
    rw [weave]
    exact (ih (fun _ e => paths _ (by omega))).append
      ((paths n (by omega)).append (show Path k (rot x n) [rot x n] (rot x (n+1)) from
        ⟨vertex.refl _ _,by rw [rot_add]; exact vertex.refl _ _⟩))

theorem weave_pool (full : Least x k) (pools : ∀ i, i<k → Pool k (f i))
    (sep : ∀ i j, i<j → j<k → ∀ y ∈ f i, y ∉ f j)
    (base : ∀ i, i<k → ∀ y ∈ f i, y ∉ ring x k) : Pool k (weave x f k) := by
  have orig := ring_pool full.2.1 full
  have within : ∀ y, y ∈ cargo f k ↔ ∃ i, i<k ∧ y ∈ f i := by simp [cargo]
  have pool : Pool k (cargo f k) := by
    constructor
    · rw [cargo,List.Nodup,List.pairwise_flatMap]
      refine ⟨fun i h => (pools i (List.mem_range.mp h)).nd,?_⟩
      apply List.pairwise_lt_range.imp_of_mem
      intro i j _ mj lt y hy v hv eq
      exact sep i j lt (List.mem_range.mp mj) y hy (eq.symm ▸ hv)
    · intro y e
      obtain ⟨i,lt,mem⟩ := (within y).mp e
      exact (pools _ lt).cyclic _ mem
    · intro y e j
      obtain ⟨i,lt,mem⟩ := (within y).mp e
      exact (within _).mpr ⟨i,lt,(pools _ lt).turns _ mem j⟩
  apply Pool.reorder _ (weave_perm x f k).symm
  refine Pool.add (l:=[]) orig pool ?_
  intro y e
  obtain ⟨i,lt,mem⟩ := (within y).mp e
  exact base _ lt _ mem

theorem weave_trace (x : Word α) (f : Slots α) (lt : i<n) :
    Trace (i+waitFor f i) (f i) (weave x f n) ∧
    At (weave x f n) (i+waitFor f (i+1)) (rot x i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [weave]
    by_cases eq : i=n
    · subst n
      constructor
      · intro j y pos
        rw [← weave_size x f i]
        exact (pos.front _).back _
      rw [wait_succ,← Nat.add_assoc,← weave_size x f i,← List.length_append,← List.append_assoc]
      exact ⟨_,[],rfl,rfl⟩
    obtain ⟨g,h⟩ := ih (by omega)
    exact ⟨fun _ _ e => (g e).front _,h.front _⟩

theorem At.weave_view (h : At (weave x f n) i y) :
    ∃ j, j<n ∧ ((∃ b, i=j+waitFor f j+b ∧ At (f j) b y) ∨
      (i=j+waitFor f (j+1) ∧ y=rot x j)) := by
  induction n with
  | zero => have := h.lt; simp [weave] at this
  | succ n ih =>
    rw [weave] at h
    rcases h.append with old|⟨b,e,a⟩
    · obtain ⟨j,lt,rest⟩ := ih old
      exact ⟨j,by omega,rest⟩
    rw [weave_size] at e
    refine ⟨n,by omega,?_⟩
    rcases a.append with g|⟨l,eq,last⟩
    · exact Or.inl ⟨b,e,g⟩
    have t := last.lt
    simp at t
    exact Or.inr ⟨by rw [wait_succ]; omega,(singleton_at last).symm⟩

def single (n : Nat) (t : Walk α) : Slots α := fun i => if i=n then t else []

theorem single_wait (n : Nat) (t : Walk α) (i : Nat) :
    waitFor (single n t) i = if n<i then t.length else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [wait_succ,ih]
    unfold single
    split <;> split <;> split <;> (try simp only [List.length_nil]) <;> omega

/-- A snapshot at a single insertion. In the last alternative, j is
    the original step index before the child was inserted. -/
structure Splice (k : Nat) (x : Word α) (n : Nat) (u t : Walk α) : Prop where
  pool : Pool k t
  path : Path k x t x
  size : t.length=k+u.length
  mem : ∀ y, y ∈ t ↔ y ∈ u ∨ y ∈ ring x k
  trace : Trace n u t
  view : ∀ i y, At t i y → (∃ b, i=n+b ∧ At u b y) ∨
    ∃ j, j<k ∧ i=j+(if j<n then 0 else u.length) ∧ y=rot x j

theorem splice (full : Least x k) (cut : n<k) (pu : Pool k u)
    (path : Path k (rot x n) u (rot x n)) (miss : x ∉ u) :
    ∃ t, Splice k x n u t := by
  let f := single n u
  have on : f n=u := by simp [f,single]
  have off : ∀ i, i≠n → f i=[] := fun i e => by simp [f,single,e]
  have only : ∀ i y, y ∈ f i → i=n ∧ y ∈ u := by
    intro i y h
    by_cases e : i=n
    · subst i; exact ⟨rfl,by rwa [on] at h⟩
    simp [off i e] at h
  refine ⟨weave x f k,?_,?_,?_,?_,?_,?_⟩
  · apply weave_pool full
    · intro i _
      by_cases e : i=n
      · subst i; rwa [on]
      rw [off i e]
      exact ⟨by simp,by simp,by simp⟩
    · intro i j lt _ y yi yj
      have := (only _ _ yi).1
      have := (only _ _ yj).1
      omega
    · intro i _ y hy g
      exact pu.fresh full.1 full.2.1 miss _ g (only i _ hy).2
  · have paths : ∀ i, i<k → Path k (rot x i) (f i) (rot x i) := by
      intro i _
      by_cases e : i=n
      · subst i; rwa [on]
      rw [off _ e]
      exact vertex.refl _ _
    have h := weave_path x k paths
    rwa [full.2.1] at h
  · rw [weave_size,single_wait,if_pos cut]
  · intro y
    rw [weave_mem]
    exact or_congr (⟨fun ⟨_,_,h⟩ => (only _ _ h).2,
      fun h => ⟨n,cut,by rwa [on]⟩⟩) Iff.rfl
  · have h := (weave_trace x f cut).1
    rw [on,single_wait,if_neg (Nat.lt_irrefl _),Nat.add_zero] at h
    exact h
  · intro i y pos
    obtain ⟨j,hj,⟨b,eq,atB⟩|⟨eq,rotated⟩⟩ := pos.weave_view
    · have id := (only _ _ atB.mem).1
      subst j
      rw [on] at atB
      rw [single_wait,if_neg (Nat.lt_irrefl _),Nat.add_zero] at eq
      exact Or.inl ⟨_,eq,atB⟩
    rw [single_wait] at eq
    exact Or.inr ⟨j,hj,by split at eq <;> split <;> omega,rotated⟩
end

/-! ## Entering a group at its scheduled rotation -/

section
variable {q k d m c l n j i p : Nat} {a z : Fin q} {P : Nat → Nat}

theorem ordinary_slot (sizes : Sizes q P) (hd : 1<d) (hm : 1<m) (ne : a≠z)
    (slot : (j+1+offset (m*d) p)%d < d-1) :
    ∃ r, let last := rot (seed d z a) j
         let f := r ++ [last]
         Pool (m*d) f ∧ Path (m*d) (rot last 1) f (rot last 1) ∧
         (∀ x, Least x d → x ∈ f) ∧ f.length%(m*d)=P d%(m*d) ∧
         (∀ y ∈ f, Ordinary (m*d) d z a y) ∧
         ∀ i y, At f i y → y (offset (m*d) (p+i)) ≠ z := by
  obtain ⟨s,t,h,ht,size,all⟩ := group_plan hd slot ne
  obtain ⟨f,hf,align,sz,more⟩ := h.with_rule hm ne
  obtain ⟨i,pos,eq⟩ := align _ h.initial j
  have ph : (i+1+offset (m*d) p)%d=((j+1+offset (m*d) p)%d)%d := by
    rw [Nat.mod_mod,Nat.add_assoc,Nat.add_assoc j,plus_mod eq]
  have dk : d ∣ m*d := Nat.dvd_mul_left _ _
  have dvd := Nat.dvd_of_mod_eq_zero (show f.length%d = 0 by
    rw [lower_mod dk sz,size,Nat.mul_mod_left])
  obtain ⟨r,perm,g⟩ := hf.cut_after (by omega) dvd pos ph
  rw [sizes.length _ (by omega) t ⟨ht,all⟩] at sz
  refine ⟨r,g.pool,g.path,?_,(congrArg (· % (m*d)) perm.length_eq.symm).trans sz,?_,?_⟩
  · intro y my
    obtain ⟨u,mem,n,rfl⟩ := h.classes ((all _).mpr my)
    obtain ⟨_,a,_⟩ := align u mem n
    exact perm.subset a.mem
  · exact fun _ e => ⟨_,ht,fun _ m => (all _).mp m,more _ (perm.symm.subset e)⟩
  · exact fun _ _ hit => g.mark (Nat.mul_pos (by omega) (by omega)) dk rfl hit

theorem Branch.group (b : Branch k) (sizes : Sizes q P) (ne : a≠z) (hc : c≤1)
    (slot : phase k (j+1) p % b.d ≠ c) :
    ∃ r, let last := rot (center b.s k b.d b.m c z a) j
         let f := r ++ [last]
         Pool k f ∧ Path k (rot last 1) f (rot last 1) ∧
         (∀ x, Least x b.d → x ∈ f) ∧ f.length%k=P b.d%k ∧
         (∀ y ∈ f, Ordinary k b.d z a y) ∧
         ∀ i y, At f i y → y (offset k (p+i)) ≠ z := by
  have lt := b.lt
  have hd := b.lo
  let shift := b.d-1+(k-c)
  have cond : (shift+j+1+offset (b.m*b.d) p)%b.d < b.d-1 := by
    rw [b.size]
    have hp := Nat.mod_lt (shift+j+1+offset k p) (by omega : 0<b.d)
    have col : (shift+c)%b.d=b.d-1 := by
      rw [show shift+c=b.d-1+k by unfold shift; omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd b.dk,
        Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
    by_cases bad : (shift+j+1+offset k p)%b.d=b.d-1
    · rw [show shift+j+1+offset k p=shift+(j+1+offset k p) by omega] at bad
      have e := (add_both (by omega : 0<b.d) shift _ _).mp (bad.trans col.symm)
      rw [Nat.mod_eq_of_lt (by omega : c<b.d)] at e
      exact False.elim (slot (by unfold phase; rw [Nat.mod_mod_of_dvd _ b.dk,e]))
    omega
  have t := ordinary_slot sizes b.lo b.wide ne cond
  rw [b.size] at t
  simp only [center,b.last,rot_add]
  simpa only [shift,rot_add] using t

def jump (k i j : Nat) := if i≤j then j-i else k+j-i

theorem jump_lt (hi : i<k) (hj : j<k) : jump k i j < k := by
  unfold jump
  split <;> omega
theorem jump_spec (hi : i<k) (_hj : j<k) : (i+jump k i j)%k=j%k := by
  unfold jump
  split
  · rw [show i+(j-i)=j by omega]
  rw [show i+(k+j-i)=k+j by omega,Nat.add_mod_left]

theorem jump_phase (hi : i<k) (hj : j<k) (p : Nat) :
    phase k j (p+jump k i j)=phase k i p := by
  rw [← phase_relocate (jump_spec hi hj),phase_tick (by omega)]

theorem rot_res {α : Type} (x : Word α) (cy : Cyclic k x) (eq : i%k=j%k) :
    rot x i=rot x j := by rw [← cy.reduce i,← cy.reduce j,eq]

theorem center_change (_hc : c≤1) (hd : 1<d) (lt : d<k) (s : Bool)
    (l : Nat) (z a : Fin q) (hi : c+ray s k d l<k) :
    vertex k (rot (center s k d l c z a) (c+ray s k d l+1))
      (rot (center s k d (l+1) c z a) (c+ray s k d l+1)) := by
  have hp : 0<k := by omega
  apply link hp (center_cy ..) (center_cy ..) hi
  intro r hr diff
  apply row_change
  intro e
  have g := (add_both hp c _ _).mpr e
  rw [show c+(k-c+r)=k+r by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hi] at g
  contradiction

theorem pair_change (_hc : c≤1) (hd : 5≤d) (lt : d<k) (s : Bool)
    (l : Nat) (z a : Fin q) (hi : c+ray s k d l<k) :
    vertex k (rot (paired s k d l c z a) (c+ray s k d l+1))
      (rot (paired s k d (l+1) c z a) (c+ray s k d l+1)) := by
  have hp : 0<k := by omega
  apply link hp (paired_cy ..) (paired_cy ..) hi
  intro r hr diff
  unfold paired patch
  split
  · rfl
  apply row_change
  intro e
  have g := (add_both hp c _ _).mpr e
  rw [show c+(k-c+r)=k+r by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hi] at g
  contradiction

theorem pair_slot (hc : c≤1) (hk : 2<k) (s : Bool)
    (d l : Nat) (z a : Fin q) :
    vertex k (rot (paired s k d l c z a) (1-c+1))
      (rot (center s k d l c z a) (1-c+1)) := by
  apply link (by omega) (paired_cy ..) (center_cy ..) (by omega : 1-c<k)
  intro r hr ne
  simp [paired,patch,Nat.mod_eq_of_lt (by omega : 1-c<k),Nat.mod_eq_of_lt hr,ne]
end

/-! ## Which marked zeros can require a backup -/

section
variable {α : Type} {z a : α} {x y : Word α} {f : Walk α}
variable {k d e i j r m l c p n g : Nat} {s : Bool} {F : Word α → Prop}

theorem reverse_zero (hd : 5≤d) (lo : 2≤l) (hi : l≤m) (ne : a≠z)
    (hr : r+1<m*d) :
    rot (paired true (m*d) d l 0 z a) 1 r = z ↔
    r=0 ∨ ∃ n, 0<n ∧ n<l ∧ r+1+n*d=m*d := by
  have hk : 1<m*d := by
    have := md_gt (by omega : 0<d) (by omega : 1<m)
    omega
  unfold paired center
  rw [Nat.sub_zero,regular_cy]
  change (if (1+r)%(m*d)=(1-0)%(m*d) then z else regular true (m*d) d l z a (1+r))=z ↔ _
  rw [Nat.add_comm,Nat.mod_eq_of_lt hr,Nat.sub_zero,Nat.mod_eq_of_lt hk]
  by_cases zero : r=0
  · simp [zero]
  rw [if_neg (by omega : r+1≠1),regular_spot ne]
  simp only [spotted,ray,if_true,Nat.mod_eq_of_lt hr]
  constructor
  · rintro ⟨n,lt,eq⟩
    by_cases none : n=0
    · simp [none] at eq
    have h := Nat.mul_pos (by omega : 0<n) (by omega : 0<d)
    have le := Nat.mul_lt_mul_of_pos_right (by omega : n<m) (by omega : 0<d)
    rw [Nat.mod_eq_of_lt (by omega : m*d-n*d<m*d)] at eq
    exact Or.inr ⟨n,by omega,lt,by omega⟩
  rintro (none|⟨n,_,lt,eq⟩)
  · contradiction
  exact ⟨n,lt,by rw [show m*d-n*d=r+1 by omega,Nat.mod_eq_of_lt hr]⟩

theorem negative_extra (hd : 5≤d) (odd : d%2=1) (lo : 2≤l) (hi : l≤m) (ne : a≠z) :
    Extra (m*d) z (rot (paired true (m*d) d l 0 z a) 1) := by
  have two := Nat.mul_le_mul_right d (show 2≤m by omega)
  rw [Nat.two_mul] at two
  let j := m*d-(d+1)
  refine ⟨d,hd,Nat.dvd_mul_left _ _,odd,?_⟩
  change 1<j ∧ _ ∧ (∀ r, j<r → _) ∧ _
  refine ⟨by omega,?_,?_,?_⟩
  · rw [reverse_zero hd lo hi ne (by omega)]
    exact Or.inr ⟨1,by decide,by omega,by rw [Nat.one_mul]; omega⟩
  · intro r lower upper hz
    rcases (reverse_zero hd lo hi ne upper).mp hz with e|⟨n,hn,_,eq⟩
    · unfold j at lower; omega
    have le := Nat.mul_le_mul_right d hn
    rw [Nat.one_mul] at le
    unfold j at lower
    omega
  by_cases short : l=2
  · left
    constructor
    · exact (reverse_zero hd lo hi ne (by omega : 0+1<m*d)).mpr (Or.inl rfl)
    intro r lr ur e
    rcases (reverse_zero hd lo hi ne (by omega : r+1<m*d)).mp e with h|⟨n,a,b,eq⟩
    · omega
    rw [show n=1 by omega,Nat.one_mul] at eq
    omega
  right
  have three := Nat.mul_le_mul_right d (show 3≤m by omega)
  rw [show 3*d=d+d+d by omega] at three
  refine ⟨by omega,?_,?_⟩
  · apply (reverse_zero hd lo hi ne (by omega)).mpr
    exact Or.inr ⟨2,by decide,by omega,by rw [Nat.two_mul]; omega⟩
  intro r lower upper e
  rcases (reverse_zero hd lo hi ne (by omega : r+1<m*d)).mp e with h|⟨n,a,b,eq⟩
  · omega
  by_cases one : n=1
  · rw [one,Nat.one_mul] at eq
    omega
  have le := Nat.mul_le_mul_right d (show 2≤n by omega)
  rw [Nat.two_mul] at le
  omega

theorem Cluster.marked_pair (h : Cluster k d c 1 z x)
    (avoid : phase k i p %d ≠ c) (hz : rot x i (offset k p)=z) :
    phase k i p=1-c := by
  rw [phase_mark h.cy] at hz
  have lt : phase k i p<k := Nat.mod_lt _ (by have := h.long; have := h.five; omega)
  have eq := (h.shape _ hz).resolve_right avoid
  rw [Nat.mod_eq_of_lt lt] at eq
  have := h.cr
  have := h.five
  rw [Nat.mod_eq_of_lt (by omega : phase k i p<d)] at avoid
  omega

theorem Cluster.leading (h : Cluster k d c 1 z x)
    (hit : phase k i p=1-c) (lead : ∀ r, r≤offset k p → rot x i r=z) :
    i%k+offset k p=1-c := by
  have := h.cr
  have := h.long
  have := h.five
  by_cases none : offset k p=0
  · simpa [phase,none] using hit
  have zero : x i=z := lead 0 (by omega)
  have next := h.tight (i:=i) (j:=1) (by decide) (by decide) zero (lead 1 (by omega))
  have le : offset k p<2 := by
    apply Nat.lt_of_not_le
    intro e
    have := h.tight (i:=i) (j:=2) (by decide) (by decide) zero (lead 2 e)
    omega
  unfold phase at hit
  rwa [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%k+offset k p<k)] at hit

theorem Cluster.endpoints (h : Cluster k d c 1 z x)
    (first : rot x i 0=z) (last : rot x i (k-1)=z) : i%k=1 := by
  have := h.five
  have := h.long
  have both : x (i+(k-1)+1)=z := by
    rw [show i+(k-1)+1=k+i by omega]
    exact (congrFun h.cy _).trans first
  have e := h.unique (i:=i+(k-1)) (by decide) last both
  have f := plus_mod (e.trans (Nat.zero_mod k).symm) 1
  rw [show i+(k-1)+1=k+i by omega,Nat.add_mod_left,Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1<k)] at f
  exact f

theorem Branch.checked_pair (b : Branch k) (ne : a≠z) (extra : ExtraGroup b.d)
    (lo : 2≤l) (hi : l≤b.m)
    (avoid : phase k i p %b.d ≠ b.c)
    (reverse : phase k i p=1-b.c → b.s=true)
    (backup : phase k i p=1-b.c → i%k+offset k p=1-b.c →
       ReservedBackup k F p (rot (paired b.s k b.d l b.c z a) i) ∨
       EndBackup k z f p (rot (paired b.s k b.d l b.c z a) i)) :
    Checked k z a F f p (rot (paired b.s k b.d l b.c z a) i) := by
  have h := b.pair_full ne extra b.side lo
  have := b.long
  have := extra.1
  have := b.side
  constructor
  · intro last early hz _
    have hit := h.marked_pair avoid hz
    refine ⟨fun r _ => paired_binary _ _ _ _ _ _ _ _,?_⟩
    intro first
    have id := h.endpoints first last
    have side : b.c=0 := by
      unfold phase at hit
      rw [← Nat.mod_add_mod,id,Nat.mod_eq_of_lt (by omega : 1+offset k p<k)] at hit
      omega
    right
    rw [rot_res _ h.cy (id.trans (Nat.mod_eq_of_lt (by omega : 1<k)).symm),reverse hit,side]
    have g := negative_extra extra.1 extra.2 lo hi ne
    rwa [b.size] at g
  intro early lead
  have hit := h.marked_pair avoid (lead _ (Nat.le_refl _))
  exact Or.inr (Or.inr (Or.inr (Or.inr (backup hit (h.leading hit lead)))))
end

/-! ## The group-end witness and the two phases of a connector -/

section
variable {α : Type} {z a : α} {x y : Word α} {t : Walk α}
variable {k d e i j r m l c p n g : Nat} {s : Bool}

theorem Cluster.end_recovery (h : Cluster k d c 1 z x)
    (entry : 2≤e) (lt : e<k) (step : j<k) (before : j<jump k e (1-c+1))
    (hit : phase k (e+j) (p+j)=1-c)
    (lead : (e+j)%k+offset k (p+j)=1-c)
    (nonempty : 0<g) (timed : ¬ k ∣ g)
    (atLast : At t (p+jump k e (1-c+1)+(g-1)) (rot y (1-c)))
    (lit : rot y (1-c) (offset k (p+jump k e (1-c+1)+(g-1))) ≠ z)
    (base : y c=z) (cy : Cyclic k y) (patching : x=patch k y (1-c) z) :
    EndBackup k z t (p+j) (rot x (e+j)) := by
  have := h.five
  have := h.long
  have := h.cr
  have eq : e+j=k+(e+j)%k := by
    by_cases low : e+j<k
    · rw [Nat.mod_eq_of_lt low] at lead; omega
    rw [Nat.mod_eq_sub_mod (by omega : k≤e+j),
      Nat.mod_eq_of_lt (by omega : e+j-k<k)]
    omega
  have cut : jump k e (1-c+1)=k+(1-c+1)-e := by
    unfold jump at *
    split at before <;> split <;> omega
  refine ⟨_,_,(e+j)%k,1-c,g,atLast,lead,by omega,?_,by omega,timed,?_,?_⟩
  · intro bad
    have zero : x 2=z := by
      unfold rot at bad
      rw [show e+j+(2-(e+j)%k)=k+2 by omega] at bad
      exact (congrFun h.cy 2).symm.trans bad
    have := h.tight (i:=0) (j:=2) (by decide) (by decide) (h.start _ (by decide)) zero
    omega
  · intro last
    rw [last] at lit
    apply lit
    rcases (by omega : c=0 ∨ c=1) with rfl|rfl
    · simp only [Nat.sub_zero,show ¬(1:Nat)=0 by decide,if_false]
      exact (end_rot cy (by omega) 0).trans base
    · simp [rot,base]
  intro r pos upper
  have mark : (e+j+offset k (p+j))%k=(1-c)%k := hit.trans (Nat.mod_eq_of_lt (by omega)).symm
  have turn := rot_res x h.cy mark
  rw [← rot_add] at turn
  change rot y (1-c) r = rot (rot x (e+j)) (offset k (p+j)) r
  rw [turn]
  rw [patching]
  simp only [rot,patch,if_neg (mod_step pos upper (1-c))]

theorem Cluster.before_last (_h : Cluster k d c 1 z x)
    (entry : 3≤e) (lt : e<k) (step : j<k)
    (lead : (e+j)%k+offset k p=1-c) :
    j<jump k e (1-c+1) := by
  unfold jump
  rw [if_neg (by omega : ¬e≤1-c+1)]
  by_cases low : e+j<k
  · rw [Nat.mod_eq_of_lt low] at lead; omega
  rw [Nat.mod_eq_sub_mod (by omega : k≤e+j),Nat.mod_eq_of_lt (by omega : e+j-k<k)] at lead
  omega

/-- Before and after a child the two marks agree modulo d. On a
    positive branch both are k-1, so neither can hit the extra zero. -/
def Legal (b : Branch k) (P : Nat → Nat) (w : Nat) :=
  w%b.d ≠ b.c ∧ (ExtraGroup b.d →
    (b.s=false → w=k-1 ∧ k ∣ P b.d) ∧ (b.s=true → ¬ k ∣ P b.d))

theorem Legal.again {b : Branch k} {P : Nat → Nat}
    (h : Legal b P (phase k i p)) (l : i<k) (r : j<k) :
    Legal b P (phase k j (p+jump k i j)) := by rwa [jump_phase l r]

theorem Legal.step {b : Branch k} {P : Nat → Nat}
    (h : Legal b P (phase k e p)) (sizes : Sizes m P)
    (size : g%k=P b.d%k)
    (time : i=j+(if j<n then 0 else g)) :
    phase k (e+j) (p+i)%b.d ≠ b.c ∧
    (ExtraGroup b.d → phase k (e+j) (p+i)=1-b.c → b.s=true) := by
  have hk := b.pos
  have md : b.d ∣ g := Nat.dvd_of_mod_eq_zero
    ((lower_mod b.dk size).trans (Nat.mod_eq_zero_of_dvd (sizes.mult _ (Nat.zero_lt_of_lt b.lo))))
  have phaseEq : phase k (e+j) (p+i)=phase k e (p+(if j<n then 0 else g)) := by
    rw [show p+i=p+(if j<n then 0 else g)+j by omega,phase_tick hk]
  rw [phaseEq]
  constructor
  · rw [phase_dvd hk b.dk (by split; exact Nat.dvd_zero _; exact md)]
    exact h.1
  intro ex hit
  cases eq : b.s with
  | true => rfl
  | false =>
    have ⟨initial,zero⟩ := (h.2 ex).1 eq
    have same : k ∣ (if j<n then 0 else g) := by
      split
      · exact Nat.dvd_zero _
      exact Nat.dvd_of_mod_eq_zero (size.trans (Nat.mod_eq_zero_of_dvd zero))
    have shift := phase_dvd hk (Nat.dvd_refl _) same e p
    rw [initial,hit,Nat.mod_eq_of_lt (by omega : k-1<k)] at shift
    have := b.long
    have := b.lo
    rw [Nat.mod_eq_of_lt (by omega : 1-b.c<k)] at shift
    omega
end

/-! ## Neighbours and distinct classes along one connector -/

section
namespace Branch
variable {α : Type} {z a : α} {x y : Word α} {k l n j i : Nat} {b : Branch k}

instance decideExtra (d : Nat) : Decidable (ExtraGroup d) := by
  unfold ExtraGroup
  infer_instance

def depth (b : Branch k) := if ExtraGroup b.d then b.m+1 else b.m

def entry (b : Branch k) (l : Nat) :=
  if l≤b.m then b.c + ray b.s k b.d (l-1) + 1 else 1-b.c+1

noncomputable def node (b : Branch k) (l : Nat) (z a : α) : Word α :=
  if l≤b.m then
    if ExtraGroup b.d then paired b.s k b.d l b.c z a else center b.s k b.d l b.c z a
  else center b.s k b.d b.m b.c z a

def PlainSide (b : Branch k) := ¬ExtraGroup b.d → b.c=0

theorem terminal (b : Branch k) (z a : α) :
    b.node b.depth z a=center b.s k b.d b.m b.c z a := by
  by_cases ex : ExtraGroup b.d <;> simp [node,depth,ex] <;> omega

theorem entry_bounds (b : Branch k) (side : b.PlainSide)
    (lo : 2≤l) (_hi : l≤b.depth) :
    0<b.entry l ∧ b.entry l<k ∧ (l≤b.m → ExtraGroup b.d → 3≤b.entry l) := by
  have := b.side
  have := b.lo
  have := b.long
  unfold entry
  split
  next cond =>
    have e := ray_bounds (by omega : 0<b.d) (by omega : 0<l-1) (by omega : l-1<b.m) b.s
    rw [b.size] at e
    by_cases ex : ExtraGroup b.d
    · have := ex.1; omega
    have := side ex
    omega
  next => omega

theorem chain_slot {q : Nat} (b : Branch k) (z a : Fin q) (side : b.PlainSide)
    (lo : 1≤l) (hi : l<b.depth) :
    vertex k (rot (b.node l z a) (b.entry (l+1)))
      (rot (b.node (l+1) z a) (b.entry (l+1))) := by
  have := b.lt
  have := b.lo
  have := b.side
  have le : l≤b.m := by unfold depth at hi; split at hi <;> omega
  by_cases next : l<b.m
  · have h := (b.entry_bounds side (by omega : 2≤l+1) hi).2.1
    simp only [entry,node,if_pos le,if_pos (show l+1≤b.m from next),Nat.add_sub_cancel] at h ⊢
    by_cases ex : ExtraGroup b.d
    · rw [if_pos ex,if_pos ex]
      exact pair_change b.side ex.1 b.lt _ _ _ _ (by omega)
    rw [if_neg ex,if_neg ex]
    exact center_change b.side b.lo b.lt _ _ _ _ (by omega)
  have ex : ExtraGroup b.d := by
    apply Classical.byContradiction
    intro no
    rw [depth,if_neg no] at hi
    contradiction
  have h := b.long
  rw [show l=b.m by omega]
  simp only [entry,node,if_pos (Nat.le_refl b.m),if_pos ex,if_neg (by omega : ¬b.m+1≤b.m)]
  exact pair_slot b.side (by omega) _ _ _ _ _

theorem node_pair (b : Branch k) (ex : ExtraGroup b.d) (hi : l<b.depth) :
    l≤b.m ∧ b.node l z a=paired b.s k b.d l b.c z a := by
  rw [depth,if_pos ex] at hi
  exact ⟨by omega,by rw [node,if_pos (by omega : l≤b.m),if_pos ex]⟩

theorem node_row (b : Branch k) (ne : a≠z) (no : ¬ExtraGroup b.d)
    (lo : 2≤l) (hi : l<b.depth) :
    l<b.m ∧ b.node l z a=center b.s k b.d l b.c z a ∧ Row k b.d z a (b.node l z a) := by
  rw [depth,if_neg no] at hi
  rw [node,if_pos (Nat.le_of_lt hi),if_neg no]
  exact ⟨hi,rfl,(b.row ne lo hi).turn b.lo b.dk b.lt _⟩

theorem node_facts (b : Branch k) (ne : a≠z) (lo : 2≤l) (hi : l<b.depth) :
    Least (b.node l z a) k ∧ ¬Ordinary k b.d z a (b.node l z a) ∧
      ∀ j, b.Uses z a (rot (b.node l z a) j) := by
  by_cases ex : ExtraGroup b.d
  · obtain ⟨le,eq⟩ := b.node_pair (z:=z) (a:=a) ex hi
    rw [eq]
    exact ⟨(b.pair_full ne ex b.side lo).primitive (by decide),b.pair_forbid ne ex b.side lo le b,
      fun j => .pair ex lo le ⟨j,rfl⟩⟩
  have g := (b.node_row ne ex lo hi).2.2
  exact ⟨g.full,g.excluded,fun j => .plain ex (g.turn b.lo b.dk b.lt j)⟩

theorem node_id (b : Branch k) (ne : a≠z) (lo : 2≤l) (hi : l<b.depth)
    (lo' : 2≤n) (hi' : n<b.depth)
    (h : Turn (b.node l z a) x) (g : Turn (b.node n z a) x) : l=n := by
  have cx := (b.node_facts ne lo hi).1.2.1
  obtain ⟨r,eq⟩ := h.compare cx b.pos g
  by_cases ex : ExtraGroup b.d
  · obtain ⟨le,eq1⟩ := b.node_pair (z:=z) (a:=a) ex hi
    obtain ⟨le',eq2⟩ := b.node_pair (z:=z) (a:=a) ex hi'
    rw [eq1,eq2] at eq
    have same := ((b.pair_full ne ex b.side lo).identify
      (b.pair_full ne ex b.side lo') eq).2.2.1
    have regs : center b.s k b.d l b.c z a = center b.s k b.d n b.c z a := by
      funext i
      rw [pair_erase b.lo b.dk b.lt b.side ne,pair_erase b.lo b.dk b.lt b.side ne,same]
    have regulars : regular b.s k b.d l z a=regular b.s k b.d n z a :=
      funext fun i => (center_at (by have := b.side; have := b.long; have := b.lo; omega : b.c≤k)
        b.s b.d l z a i).symm.trans ((congrFun regs _).trans (center_at (by
          have := b.side; have := b.long; have := b.lo; omega : b.c≤k) _ _ _ _ _ _))
    by_cases a1 : l=b.m
    · by_cases a2 : n=b.m
      · omega
      rw [a1,b.last] at regulars
      have full := (b.row ne lo' (by omega)).full
      rw [← regulars] at full
      have := full.order_eq ((b.root ne).rotated _)
      have := b.lt; omega
    by_cases a2 : n=b.m
    · rw [a2,b.last] at regulars
      have full := (b.row ne lo (by omega)).full
      rw [regulars] at full
      have := full.order_eq ((b.root ne).rotated _)
      have := b.lt; omega
    exact b.regular_id ne lo (by omega) lo' (by omega) (j:=0) (by rwa [rot_zero])
  obtain ⟨a1,f,_⟩ := b.node_row ne ex lo hi
  obtain ⟨a2,f',_⟩ := b.node_row ne ex lo' hi'
  rw [f,f'] at eq
  unfold center at eq
  rw [rot_add] at eq
  have turns : Turn (regular b.s k b.d l z a) (rot (regular b.s k b.d l z a) (k-b.c)) := ⟨_,rfl⟩
  obtain ⟨_,e⟩ := turns.compare (regular_cy _ k _ _ _ _) b.pos
    (show Turn (regular b.s k b.d n z a) _ from ⟨_,eq⟩)
  exact b.regular_id ne lo a1 lo' a2 e

end Branch
end

/-! ## A complete branch including its group and witnesses -/

section
namespace Branch
variable {q k l i j p n : Nat} {b : Branch k} {bs : List (Branch k)} {P : Nat → Nat}
variable {a z : Fin q} {s t u : Walk (Fin q)} {x : Word (Fin q)}

structure Load (b : Branch k) (bs : List (Branch k)) (P : Nat → Nat)
    (z a : Fin q) (p l : Nat) (s : Walk (Fin q)) : Prop where
  pool : Pool k s
  path : Path k (rot (b.node l z a) (b.entry l)) s (rot (b.node l z a) (b.entry l))
  size : s.length%k=P b.d%k
  every : ∀ x, Least x b.d → x ∈ s
  safe : Clean k z a (Ban bs z a) p s
  src : ∀ y ∈ s, Ordinary k b.d z a y ∨ ∃ u, l≤u ∧ u<b.depth ∧ Turn (b.node u z a) y
  last : l=b.depth → ExtraGroup b.d →
    let y := rot (center b.s k b.d b.m b.c z a) (1-b.c)
    At s (s.length-1) y ∧ y (offset k (p+(s.length-1))) ≠ z

theorem Load.uses (lo : 2≤l) (ne : a≠z) (h : Load b bs P z a p l s)
    (mem : x ∈ s) : Uses b z a x := by
  rcases h.src x mem with g|⟨u,le,hi,j,rfl⟩
  · exact .group g
  exact (b.node_facts ne (by omega : 2≤u) hi).2.2 j

theorem load_root (b : Branch k) (bs : List (Branch k)) (sizes : Sizes q P)
    (ne : a≠z) (side : b.PlainSide) (leg : Legal b P (phase k (b.entry b.depth) p)) :
    ∃ s, Load b bs P z a p b.depth s := by
  have lo : 2≤b.depth := by have := b.wide; unfold depth; split <;> omega
  have h := (b.entry_bounds side lo (Nat.le_refl _)).1
  let u := b.entry b.depth-1
  have ue : u+1=b.entry b.depth := Nat.sub_add_cancel h
  obtain ⟨r,pool,path,all,size,group,good⟩ :=
    b.group sizes ne b.side (j:=u) (p:=p) (by rw [ue]; exact leg.1)
  refine ⟨_,pool,?_,size,all,Guarded good,fun _ e => Or.inl (group _ e),?_⟩
  · rw [b.terminal]
    rw [rot_add,ue] at path
    exact path
  · intro _ ex
    have e : u=1-b.c := by simp [u,depth,entry,ex,show ¬b.m+1≤b.m by omega]
    have pos : At (r++[rot (center b.s k b.d b.m b.c z a) u])
        ((r++[rot (center b.s k b.d b.m b.c z a) u]).length-1)
        (rot (center b.s k b.d b.m b.c z a) u) := ⟨r,[],rfl,by simp⟩
    dsimp only
    rw [← e]
    exact ⟨pos,good _ _ pos⟩

theorem Load.new_class (ne : a≠z) (lo : 2≤l) (lt : l<b.depth)
    (h : Load b bs P z a p (l+1) s) : rot (b.node l z a) (b.entry l) ∉ s := by
  intro bad
  have ⟨full,absent,_⟩ := b.node_facts ne lo lt
  rcases h.src _ bad with ord|⟨u,le,hi,turn⟩
  · exact absent (Turn.pull (P:=Ordinary k b.d z a) b.pos full.2.1
      (fun g => g.turn b.lo b.dk b.lt) ⟨_,rfl⟩ ord)
  have e := b.node_id ne lo lt (by omega : 2≤u) hi ⟨_,rfl⟩ turn
  omega

/-- Check the leading zeros in the last connector. Its child provides
    the actual last edge at h. -/
theorem Load.last_case (ne : a≠z) (extra : ExtraGroup b.d)
    (leg : Legal b P (phase k (b.entry b.m) p))
    (entry : 3≤b.entry b.m) (lt : b.entry b.m<k)
    (cut : n=jump k (b.entry b.m) (1-b.c+1))
    (child : Load b bs P z a (p+n) (b.m+1) s) (tr : Trace (p+n) s t)
    (step : j<k) (time : i=j+(if j<n then 0 else s.length))
    (hit : phase k (b.entry b.m+j) (p+i)=1-b.c)
    (lead : (b.entry b.m+j)%k+offset k (p+i)=1-b.c) :
    EndBackup k z t (p+i) (rot (paired b.s k b.d b.m b.c z a) (b.entry b.m+j)) := by
  subst n
  have pair := b.pair_full ne extra b.side b.wide
  have before := pair.before_last entry lt step lead
  rw [if_pos before,Nat.add_zero] at time
  subst i
  have hitEntry : phase k (b.entry b.m) p = 1-b.c := by rwa [phase_tick b.pos] at hit
  have dir : b.s=true := by
    cases eq : b.s with
    | true => rfl
    | false =>
      have f := ((leg.2 extra).1 eq).1
      have := b.long
      have := b.lo
      omega
  have nz : ¬k ∣ s.length := by
    intro dv
    exact (leg.2 extra).2 dir (Nat.dvd_of_mod_eq_zero
      (child.size.symm.trans (Nat.mod_eq_zero_of_dvd dv)))
  obtain ⟨atEnd,marked⟩ := child.last (by simp [depth,extra]) extra
  have uc : center b.s k b.d b.m b.c z a b.c=z := by
    have le : b.c≤k := by have := b.side; have := b.pos; omega
    have e := center_at le b.s b.d b.m z a 0
    rw [Nat.add_zero] at e
    exact e.trans (row_zero (by have := b.wide; omega) _ _ _ _ _)
  exact pair.end_recovery (by omega) lt step before hit lead
    (by have := atEnd.lt; omega) nz (tr atEnd) marked uc (center_cy ..) rfl

theorem load_down (lo : 2≤l) (lt : l<b.depth) (mem : b∈bs)
    (ne : a≠z) (side : b.PlainSide) (sizes : Sizes q P)
    (leg : Legal b P (phase k (b.entry l) p))
    (cut : n=jump k (b.entry l) (b.entry (l+1)))
    (child : Load b bs P z a (p+n) (l+1) s) :
    ∃ t, Load b bs P z a p l t := by
  have ⟨_,bound,large⟩ := b.entry_bounds side lo (Nat.le_of_lt lt)
  have up := (b.entry_bounds side (by omega : 2≤l+1) lt).2.1
  have step : n<k := cut.symm ▸ jump_lt bound up
  have slot : (b.entry l+n)%k=b.entry (l+1)%k := by rw [cut,jump_spec bound up]
  have ⟨full,_,_⟩ := b.node_facts ne lo lt
  have path : Path k (rot (rot (b.node l z a) (b.entry l)) n)
      s (rot (rot (b.node l z a) (b.entry l)) n) := by
    rw [rot_add,rot_res _ full.2.1 slot]
    have v := b.chain_slot z a side (by omega) lt
    have back : Path k (rot (b.node (l+1) z a) (b.entry (l+1))) []
        (rot (b.node l z a) (b.entry (l+1))) := v.symm
    simpa using (child.path.before v).append back
  obtain ⟨t,g⟩ := splice (full.rotated _) step child.pool path (child.new_class ne lo lt)
  refine ⟨t,g.pool,g.path,by rw [g.size,Nat.add_mod_left,child.size],?_,?_,?_,?_⟩
  · exact fun x h => (g.mem _).mpr (Or.inl (child.every x h))
  · intro u tr i x pos
    have tc := g.trace.trans tr
    rcases g.view _ _ pos with ⟨r,rfl,h⟩|⟨j,hj,time,rfl⟩
    · rw [← Nat.add_assoc]
      exact child.safe _ tc _ _ h
    rw [rot_add]
    have ⟨avoid,dir⟩ := leg.step sizes child.size time
    by_cases ex : ExtraGroup b.d
    · obtain ⟨le,eq⟩ := b.node_pair (z:=z) (a:=a) ex lt
      rw [eq]
      apply b.checked_pair ne ex lo le avoid (dir ex)
      intro hit lead
      by_cases last : l=b.m
      · subst l
        right
        have lastSlot : n=jump k (b.entry b.m) (1-b.c+1) := by
          rw [cut]
          simp [entry,show ¬b.m+1≤b.m by omega]
        exact Load.last_case ne ex leg (large le ex) bound lastSlot child tc hj time hit lead
      let ticket : Ticket bs := ⟨b,mem,ex,l,lo,by omega⟩
      exact Or.inl (ticket.backup z a hit)
    · obtain ⟨_,eq,_⟩ := b.node_row ne ex lo lt
      rw [eq]
      apply Checked.lit
      rw [phase_mark (center_cy ..)]
      exact fun f => avoid (center_col (by have := b.side; have := b.lo; omega : b.c<b.d) b.dk b.lt ne f)
  · intro y my
    rcases (g.mem _).mp my with cy|cy
    · rcases child.src _ cy with h|⟨v,lower,upper,f⟩
      · exact Or.inl h
      exact Or.inr ⟨_,by omega,upper,f⟩
    obtain ⟨j,_,e⟩ := List.mem_map.mp cy
    rw [rot_add] at e
    exact Or.inr ⟨l,Nat.le_refl _,lt,_,e.symm⟩
  · intro eq; omega

theorem load (lo : 2≤l) (hi : l≤b.depth) (mem : b∈bs)
    (ne : a≠z) (side : b.PlainSide) (sizes : Sizes q P)
    (leg : Legal b P (phase k (b.entry l) p)) :
    ∃ t, Load b bs P z a p l t := by
  suffices aux : ∀ n l p, 2≤l → l+n=b.depth → Legal b P (phase k (b.entry l) p) →
      ∃ t, Load b bs P z a p l t from aux (b.depth-l) l p lo (by omega) leg
  intro n
  induction n with
  | zero =>
    intro i p _ eq legal
    rw [show i=b.depth by omega] at legal ⊢
    exact load_root b bs sizes ne side legal
  | succ n ih =>
    intro i p lower eq legal
    have a := (b.entry_bounds side lower (by omega)).2.1
    have c := (b.entry_bounds side (by omega : 2≤i+1) (by omega)).2.1
    obtain ⟨u,child⟩ := ih (i+1) _ (by omega) (by omega) (legal.again a c)
    exact load_down lower (by omega) mem ne side sizes legal rfl child

end Branch
end

/-! ## Ordering the proper divisors on S and H -/

section
variable {k r d e p w i n q : Nat} {P : Nat → Nat}
variable {ds es : List Nat} {bs cs : List (Branch k)} {b g : Branch k}

/-- The frame with r=2 is S and the frame with r=1 is H. -/
def Proper (k r d : Nat) :=
  1<d ∧ d<k ∧ d ∣ k ∧ (if ExtraGroup d then r=2 else r=1)

def Forward (k : Nat) (P : Nat → Nat) (d : Nat) :=
  d=3 ∨ (ExtraGroup d ∧ k ∣ P d)

def Earlier (k : Nat) (P : Nat → Nat) (d e : Nat) :=
  (Forward k P d ∧ Forward k P e ∧ d<e) ∨
  (Forward k P d ∧ ¬Forward k P e) ∨
  (¬Forward k P d ∧ ¬Forward k P e ∧ e<d)

structure Agenda (k r : Nat) (P : Nat → Nat) (ds : List Nat) : Prop where
  mem : ∀ d, d∈ds ↔ Proper k r d
  order : ds.Pairwise (Earlier k P)

theorem agenda (k r : Nat) (P : Nat → Nat) : ∃ ds, Agenda k r P ds := by
  classical
  let l := (List.range k).filter (fun d => decide (Proper k r d ∧ Forward k P d))
  let t := (List.range k).filter (fun d => decide (Proper k r d ∧ ¬Forward k P d))
  have ml : ∀ d, d∈l ↔ Proper k r d ∧ Forward k P d := by
    intro d
    simp only [l,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨h.1.2.1,h⟩⟩
  have mt : ∀ d, d∈t ↔ Proper k r d ∧ ¬Forward k P d := by
    intro d
    simp only [t,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨h.1.2.1,h⟩⟩
  refine ⟨l++t.reverse,?_,?_⟩
  · intro d
    rw [List.mem_append,List.mem_reverse,ml,mt]
    by_cases h : Forward k P d <;> simp [h]
  rw [List.pairwise_append,List.pairwise_reverse]
  have hl : l.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have ht : t.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨hl.imp_of_mem ?_,ht.imp_of_mem ?_,?_⟩
  · intro i j a b lt
    exact Or.inl ⟨((ml _).mp a).2,((ml _).mp b).2,lt⟩
  · intro i j a b lt
    exact Or.inr (Or.inr ⟨((mt _).mp b).2,((mt _).mp a).2,lt⟩)
  intro i a j b
  exact Or.inr (Or.inl ⟨((ml _).mp a).2,((mt _).mp (List.mem_reverse.mp b)).2⟩)

theorem Agenda.nd (h : Agenda k r P ds) : ds.Nodup := by
  apply h.order.imp
  intro i j eq same
  subst j
  rcases eq with ⟨_,_,lt⟩|⟨f,g⟩|⟨_,_,lt⟩
  · omega
  · contradiction
  omega

theorem Agenda.odd (h : Agenda k 2 P ds) : OddSlots k ds := by
  refine ⟨h.nd,?_⟩
  intro d
  rw [h.mem]
  unfold Proper ExtraGroup
  split <;> omega

theorem whole (hk : 2<k) (s : Agenda k 2 P ds) (h : Agenda k 1 P es) :
    Divisors k (1::k::(ds++es)) := by
  have all : ∀ d, d∈ds++es ↔ 1<d ∧ d<k ∧ d ∣ k := by
    intro d
    rw [List.mem_append,s.mem,h.mem]
    unfold Proper
    split <;> simp
  constructor
  · rw [List.nodup_cons,List.nodup_cons,List.mem_cons,all,all,List.nodup_append]
    refine ⟨by omega,by omega,s.nd,h.nd,?_⟩
    intro d a e b eq
    subst e
    have u := ((s.mem _).mp a).2.2.2
    have v := ((h.mem _).mp b).2.2.2
    split at u <;> split at v <;> omega
  intro d
  simp only [List.mem_cons,all]
  constructor
  · rintro (rfl|rfl|⟨_,_,dv⟩)
    · exact ⟨by decide,Nat.one_dvd _⟩
    · exact ⟨by omega,Nat.dvd_refl _⟩
    exact ⟨by omega,dv⟩
  rintro ⟨lo,dv⟩
  have := Nat.le_of_dvd (by omega : 0<k) dv
  omega

/-- Timing conditions for the branches still to be visited. -/
def LaneTime (k : Nat) (P : Nat → Nat) (d w : Nat) :=
  (ExtraGroup d → k ∣ P d → w=k-1) ∧
  (d=3 → (w+1)%3=0) ∧ (d%2=0 → (w+1)%2=0)

theorem proper_even (hd : 1<d) (sz : Sizes q P) : 2 ∣ P d := by
  by_cases even : d%2=0
  · exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even) (sz.mult _ (by omega))
  exact Nat.dvd_trans (by decide : 2 ∣ 6) (sz.six hd (by omega))

theorem LaneTime.move (sz : Sizes q P) (h : Proper k r d) (g : Proper k r e)
    (order : Earlier k P d e) (old : LaneTime k P e (phase k i p)) :
    LaneTime k P e (phase k i (p+P d)) := by
  have ⟨lo,lt,_,_⟩ := h
  have hk : 0<k := by omega
  refine ⟨?_,?_,?_⟩
  · intro ex dv
    have prev : k ∣ P d := by
      have f : Forward k P e := Or.inr ⟨ex,dv⟩
      have fw : Forward k P d := by
        rcases order with ⟨a,_⟩|⟨a,_⟩|⟨_,a,_⟩ <;> first | assumption | contradiction
      rcases fw with three|pair
      · have u := h.2.2.2
        have v := g.2.2.2
        rw [if_pos ex] at v
        rw [if_neg (by unfold ExtraGroup; omega : ¬ExtraGroup d)] at u
        omega
      exact pair.2
    have eq := phase_dvd hk (Nat.dvd_refl k) prev i p
    unfold phase at eq
    simp only [Nat.mod_mod] at eq
    exact eq.trans (old.1 ex dv)
  · intro three
    have f : Forward k P e := Or.inl three
    have lt' : d<e := by
      rcases order with ⟨_,_,a⟩|⟨_,a⟩|⟨_,a,_⟩ <;> first | assumption | contradiction
    have fw : Forward k P d := by
      rcases order with ⟨a,_⟩|⟨a,_⟩|⟨_,a,_⟩ <;> first | assumption | contradiction
    unfold Forward ExtraGroup at fw; omega
  intro even
  have f := phase_dvd hk (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even) g.2.2.1)
    (proper_even lo sz) i p
  exact (plus_mod f 1).trans (old.2.2 even)

theorem LaneTime.init (h : Proper k r d) (hk : 2<k) :
    LaneTime k P d (k-1) := by
  have dv := h.2.2.1
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro three
    rw [Nat.sub_add_cancel (by omega : 1≤k),← three]
    exact Nat.mod_eq_zero_of_dvd dv
  intro even
  rw [Nat.sub_add_cancel (by omega : 1≤k)]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even) dv)
end

/-! ## Choosing a direction, a column and a legal entry -/

section
variable {k r d e p w i n q : Nat} {P : Nat → Nat}
variable {ds : List Nat} {bs cs : List (Branch k)} {b g : Branch k}

def Lane (r : Nat) (P : Nat → Nat) (b : Branch k) :=
  Proper k r b.d ∧ b.PlainSide ∧ (b.s=false ↔ Forward k P b.d)

theorem Lane.entry (h : Lane r P b) :
    r+1 ≤ b.entry 2 ∧ b.entry 2<k ∧
    b.entry 2=b.c+(if b.s then k-b.d else b.d)+1 := by
  have v : 2≤b.m := b.wide
  have eq : b.entry 2=b.c+(if b.s then k-b.d else b.d)+1 := by
    simp [Branch.entry,v,ray]
  have size := b.long
  have lo := b.lo
  have side := b.side
  have f := h.1.2.2.2
  refine ⟨?_,?_,eq⟩
  · rw [eq]
    split at f <;> split <;> omega
  rw [eq]
  by_cases ex : ExtraGroup b.d
  · have := ex.1; split <;> omega
  have := h.2.1 ex
  split <;> omega

theorem Lane.sorted (h : Lane r P b) (g' : Lane r P g)
    (earlier : Earlier k P b.d g.d) : b.entry 2<g.entry 2 := by
  have := b.side
  have := g.side
  have := b.long
  have := g.long
  have x := h.1.2.2.2
  have y := g'.1.2.2.2
  have dx : b.c=0 ∨ ExtraGroup b.d := by
    by_cases e : ExtraGroup b.d
    · exact Or.inr e
    exact Or.inl (h.2.1 e)
  have dy : g.c=0 ∨ ExtraGroup g.d := by
    by_cases e : ExtraGroup g.d
    · exact Or.inr e
    exact Or.inl (g'.2.1 e)
  rw [h.entry.2.2,g'.entry.2.2]
  unfold Earlier at earlier
  rw [← h.2.2,← g'.2.2] at earlier
  rcases earlier with ⟨a,c,lt⟩|⟨a,c⟩|⟨a,c,lt⟩
  · rw [a,c]
    simp only [Bool.false_eq_true,if_false]
    unfold ExtraGroup at *
    split at x <;> split at y <;> omega
  · have diff : b.d≠g.d := by
      intro e
      exact c (g'.2.2.mpr (e ▸ (h.2.2.mp a)))
    have zero : b.c=0 ∨ b.d+g.d+1<k := by
      by_cases ex : ExtraGroup b.d
      · rw [if_pos ex] at x
        split at y
        next ex' =>
          have := ex.2; have := ex'.2
          exact Or.inr (by omega)
        omega
      exact Or.inl (h.2.1 ex)
    have c' : g.s=true := by cases eq : g.s <;> first | rfl | contradiction
    simp only [a,c',Bool.false_eq_true,if_false,if_true]
    omega
  · have a' : b.s=true := by cases v : b.s <;> first | rfl | contradiction
    have c' : g.s=true := by cases v : g.s <;> first | rfl | contradiction
    simp only [a',c',if_true]
    unfold ExtraGroup at *
    split at x <;> split at y <;> omega

theorem select_lane (h : Proper k r d) (time : LaneTime k P d w) :
    ∃ b : Branch k, b.d=d ∧ Lane r P b ∧ Legal b P w := by
  classical
  obtain ⟨lo,lt,dv,hr⟩ := h
  let s := if Forward k P d then false else true
  have fw : s=false ↔ Forward k P d := by simp [s]
  by_cases ex : ExtraGroup d
  · let c := if w%d=0 then 1 else 0
    have side : c≤1 := by unfold c; split <;> omega
    refine ⟨⟨d,s,c,lo,lt,dv,side⟩,rfl,⟨⟨lo,lt,dv,hr⟩,fun no => False.elim (no ex),fw⟩,?_,?_⟩
    · change w%d≠c
      unfold c; split <;> omega
    intro _
    constructor
    · intro f
      have g := ((fw.mp f).resolve_left (by have := ex.1; omega)).2
      exact ⟨time.1 ex g,g⟩
    intro rev a
    have t := fw.mpr (Or.inr ⟨ex,a⟩)
    exact Bool.noConfusion (t.symm.trans rev)
  refine ⟨⟨d,s,0,lo,lt,dv,by decide⟩,rfl,⟨⟨lo,lt,dv,hr⟩,fun _ => rfl,fw⟩,?_,
    fun e => False.elim (ex e)⟩
  change w%d≠0
  by_cases e : d=3
  · have := time.2.1 e
    rw [e]; omega
  have even : d%2=0 := by unfold ExtraGroup at ex; omega
  intro eq
  have := lower_mod (Nat.dvd_of_mod_eq_zero even) (show w%d=0%d by rw [eq,Nat.zero_mod])
  have := time.2.2 even
  omega

/-- The phase at the beginning of the frame already accounts for the
    durations of all preceding branches. -/
inductive Program (k r : Nat) (P : Nat → Nat) : Nat → List (Branch k) → Prop where
  | nil (p) : Program k r P p []
  | cons {b : Branch k} {bs p} (lane : Lane r P b)
      (legal : Legal b P (phase k (r+1) p))
      (first : ∀ g∈bs, b.entry 2<g.entry 2)
      (tail : Program k r P (p+P b.d) bs) : Program k r P p (b::bs)

theorem Program.lane (prog : Program k r P p bs) (m : b∈bs) : Lane r P b := by
  induction prog with
  | nil => contradiction
  | cons h _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl|g
    · exact h
    exact ih g

theorem Program.shift (prog : Program k r P p bs) (eq : n%k=p%k) : Program k r P n bs := by
  induction prog generalizing n with
  | nil => exact .nil _
  | cons lane legal first _ ih =>
    apply Program.cons lane _ first (ih (plus_mod eq _))
    unfold phase offset at legal ⊢
    rwa [eq]

theorem arrange (sz : Sizes q P) (order : ds.Pairwise (Earlier k P))
    (prop : ∀ d∈ds, Proper k r d)
    (times : ∀ d∈ds, LaneTime k P d (phase k (r+1) p)) :
    ∃ bs, bs.map Branch.d=ds ∧ Program k r P p bs := by
  induction ds generalizing p with
  | nil => exact ⟨[],rfl,.nil _⟩
  | cons d ds ih =>
    have head := prop d List.mem_cons_self
    have ⟨before,sorted⟩ := List.pairwise_cons.mp order
    obtain ⟨b,id,lane,leg⟩ := select_lane head (times _ List.mem_cons_self)
    have rest : ∀ e∈ds, Proper k r e := fun _ m => prop _ (List.mem_cons_of_mem _ m)
    obtain ⟨bs,codes,prog⟩ := ih (p:=p+P d) sorted rest (fun e m =>
      LaneTime.move sz head (rest e m) (before e m) (times _ (List.mem_cons_of_mem _ m)))
    refine ⟨b::bs,by simp [codes,id],.cons lane leg ?_ (by rw [id]; exact prog)⟩
    intro g mg
    apply lane.sorted (prog.lane mg)
    rw [id]
    exact before _ (codes ▸ List.mem_map_of_mem mg)
end

/-! ## Placing entire branches at their actual times -/

section
variable {α : Type} {t : Walk α} {f : Slots α} {k r d p i j n q : Nat}
variable {P : Nat → Nat} {z a : Fin q} {bs cs all : List (Branch k)} {b : Branch k}

theorem sum_mod {e m : Nat} (h : d%k=e%k) (g : n%k=m%k) :
    (d+n)%k=(e+m)%k := by rw [Nat.add_mod,h,g,← Nat.add_mod]

def beforeAt (f : Slots α) (j : Nat) (t : Walk α) : Slots α :=
  fun i => if i=j then t else f i

theorem wait_none (h : ∀ i, i<j → f i=[]) : waitFor f j=0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [wait_succ,ih (fun i e => h i (by omega)),h _ (by omega)]
    rfl

theorem wait_before (h : ∀ i, i≤j → f i=[]) (t : Walk α) (n : Nat) :
    waitFor (beforeAt f j t) n=if j<n then t.length+waitFor f n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wait_succ,ih,wait_succ]
    unfold beforeAt
    rcases (by omega : n<j ∨ n=j ∨ j<n) with lt|rfl|lt
    · rw [if_neg (by omega : ¬j<n),if_neg (by omega : ¬n=j),h _ (by omega),
        if_neg (by omega : ¬j<n+1)]
      rfl
    · rw [if_neg (by omega : ¬n<n),if_pos rfl,if_pos (by omega : n<n+1),h _ (by omega),
        wait_none (fun i e => h i (by omega))]
      simp
    rw [if_pos lt,if_neg (by omega : n≠j),if_pos (by omega : j<n+1),Nat.add_assoc]

def delay (P : Nat → Nat) (bs : List (Branch k)) := ((bs.map Branch.d).map P).sum

structure Placed (r : Nat) (all bs : List (Branch k)) (P : Nat → Nat)
    (z a : Fin q) (p : Nat) (f : Slots (Fin q)) : Prop where
  inside : ∀ i, f i=[] ∨ ∃ b∈bs, r+1+i=b.entry 2 ∧
    b.Load all P z a (p+(i+waitFor f i)) 2 (f i)
  every : ∀ b∈bs, ∃ i, r+1+i=b.entry 2 ∧ b.Load all P z a (p+(i+waitFor f i)) 2 (f i)
  count : ∀ n, k≤r+1+n → waitFor f n % k=delay P bs % k

theorem place (ne : a≠z) (sz : Sizes q P) (prog : Program k r P p bs)
    (inc : ∀ b∈bs, b∈all) : ∃ f, Placed r all bs P z a p f := by
  induction bs generalizing p with
  | nil =>
    refine ⟨fun _ => [],fun _ => Or.inl rfl,by simp,?_⟩
    intro n _
    rw [wait_none (fun _ _ => rfl)]; rfl
  | cons b bs ih =>
    cases prog
    rename_i lane legal first tail
    let j := b.entry 2-(r+1)
    have eq : r+1+j=b.entry 2 := by have := lane.entry.1; unfold j; omega
    have leg : Legal b P (phase k (b.entry 2) (p+j)) := by
      rw [← eq,phase_tick b.pos]
      exact legal
    have dep : 2≤b.depth := by have := b.wide; unfold Branch.depth; split <;> omega
    obtain ⟨t,u⟩ := Branch.load (by decide : 2≤2) dep
      (inc b List.mem_cons_self) ne lane.2.1 sz leg
    obtain ⟨f,g⟩ := ih (p:=p+t.length) (tail.shift (sum_mod rfl u.size)) (fun _ m => inc _ (List.mem_cons_of_mem _ m))
    have none : ∀ i, i≤j → f i=[] := by
      intro i h
      rcases g.inside i with a|⟨c,m,e,_⟩
      · exact a
      have := first _ m
      omega
    let h := beforeAt f j t
    have here : h j=t ∧ waitFor h j=0 := by rw [wait_before none]; simp [h,beforeAt]
    have own : b.Load all P z a (p+(j+waitFor h j)) 2 (h j) := by
      rw [here.1,here.2,Nat.add_zero]
      exact u
    have keep : ∀ c∈bs, ∀ i, r+1+i=c.entry 2 →
        c.Load all P z a (p+t.length+(i+waitFor f i)) 2 (f i) →
        c.Load all P z a (p+(i+waitFor h i)) 2 (h i) := by
      intro c m i e old
      have := first _ m
      have gt : j<i := by omega
      have shift : p+(i+waitFor h i)=p+t.length+(i+waitFor f i) := by
        rw [wait_before none,if_pos gt]; omega
      rw [shift,show h i=f i by simp [h,beforeAt,show i≠j by omega]]
      exact old
    refine ⟨h,?_,?_,?_⟩
    · intro i
      by_cases same : i=j
      · subst i; exact Or.inr ⟨b,List.mem_cons_self,eq,own⟩
      rcases g.inside i with a|⟨c,m,e,old⟩
      · exact Or.inl (by simp [h,beforeAt,same,a])
      exact Or.inr ⟨c,List.mem_cons_of_mem _ m,e,keep _ m _ e old⟩
    · intro c mc
      rcases List.mem_cons.mp mc with rfl|m
      · exact ⟨_,eq,own⟩
      obtain ⟨i,e,old⟩ := g.every c m
      exact ⟨i,e,keep c m i e old⟩
    intro n hn
    have := lane.entry.2.1
    rw [wait_before none,if_pos (by omega : j<n)]
    exact sum_mod u.size (g.count n hn)
end

/-! ## Entry and exit words for the two frames -/

section
variable {α : Type} {x y : Word α} {z a : α} {k r n i j p q : Nat} {P : Nat → Nat}
variable {t : Walk α}

theorem Path.rebase (h : Path k x t x) (v : vertex k y x) : Path k y t y := by
  have back : Path k x [] y := v.symm
  simpa using (h.before v).append back

theorem simple_run (ne : a≠z) (lo : 0<i) (hi : i<k) : Simple k (run k z a i) := by
  have cut : ∀ p, run k z a i p ≠ run k z a i (p+1) → p%k=i-1 ∨ p%k=k-1 := by
    intro p g
    have u := Nat.mod_lt p (by omega : 0<k)
    by_cases last : p%k=k-1
    · exact Or.inr last
    have v : p%k+1<k := by omega
    simp only [run,canon] at g
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt v] at g
    split at g <;> split at g <;> first | contradiction | omega
  refine ⟨?_,Or.inr (run_least ne lo hi)⟩
  intro b c d a1 a2 a3 neq
  have := cut b a1
  have := cut c a2
  have := cut d a3
  omega

theorem simple_const (k : Nat) (z : α) : Simple k (const z) :=
  ⟨fun _ _ _ bad => False.elim (bad rfl),Or.inl (const_cyc _ _)⟩

/-- The two frame words have a block of zeros at the beginning. -/
def band (k r : Nat) (z a : α) := run k a z r
def start (k r : Nat) (z a : α) := rot (band k r z a) (r+1)

theorem band_at (hi : i<k) (r : Nat) (z a : α) :
    band k r z a i = if i<r then z else a := run_at hi a z r

theorem band_cy (k r : Nat) (z a : α) : Cyclic k (band k r z a) := run_cyc ..

theorem band_run (le : r≤k) (hk : 0<k) (z a : α) :
    rot (band k r z a) r = run k z a (k-r) := by
  apply agree hk ((band_cy ..).rotated _) (run_cyc ..)
  intro i hi
  rw [rot,run_at hi]
  by_cases lt : r+i<k
  · rw [band_at lt,if_neg (by omega : ¬r+i<r),if_pos (by omega : i<k-r)]
  rw [← (band_cy ..).coord (r+i),Nat.mod_eq_sub_mod (by omega : k≤r+i),
    Nat.mod_eq_of_lt (by omega : r+i-k<k),band_at (by omega : r+i-k<k),
    if_pos (by omega : r+i-k<r),if_neg (by omega : ¬i<k-r)]

theorem start_run (le : r≤k) (hk : 0<k) (z a : α) :
    start k r z a = rot (run k z a (k-r)) 1 := by
  rw [start,← rot_add,band_run le hk]

theorem start_last (le : r≤k) (hk : 0<k) (z a : α) :
    rot (start k r z a) (k-1) = run k z a (k-r) := by
  rw [start_run le hk,rot_add,show 1+(k-1)=k by omega,run_cyc]

theorem start_least (ne : a≠z) (lo : 0<r) (hi : r<k) :
    Least (start k r z a) k := (run_least ne.symm lo hi).rotated _

theorem start_simple (ne : a≠z) (lo : 0<r) (hi : r<k) :
    Simple k (start k r z a) := (simple_run ne.symm lo hi).turn (by omega) _

theorem center_single (hk : 0<k) (hc : i<k) (hj : j<k) (s : Bool) (d : Nat) (z a : α) :
    center s k d 1 i z a j = if j=i then z else a := by
  classical
  have one : spotted s k d 1 (k-i+j) ↔ j=i := by
    have eq : (k-i+j)%k=0 ↔ j=i := by
      have l : (k-i+i)%k=0 := by rw [Nat.sub_add_cancel (by omega : i≤k),Nat.mod_self]
      rw [← l,add_both hk,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hc]
    constructor
    · rintro ⟨n,lt,h⟩
      rw [show n=0 by omega] at h
      apply eq.mp
      cases s <;> simpa [ray] using h
    intro a
    refine ⟨0,by decide,?_⟩
    cases s <;> simp [ray,eq.mpr a]
  simp only [center,rot,regular,one]

theorem Lane.origin {b : Branch k} (h : Lane r P b) (z a : α) :
    b.node 1 z a=band k r z a := by
  have v := b.wide
  have hk := b.pos
  have hl := b.long
  have lo := b.lo
  have c := b.side
  have hr := h.1.2.2.2
  rw [Branch.node,if_pos (by omega : 1≤b.m)]
  by_cases ex : ExtraGroup b.d
  · rw [if_pos ex] at hr
    rw [if_pos ex,hr]
    apply agree hk (paired_cy ..) (band_cy ..)
    intro i hi
    rw [band_at hi,paired,patch,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega : 1-b.c<k),
      center_single hk (by omega) hi]
    split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)
  rw [if_neg ex] at hr
  rw [if_neg ex,hr,h.2.1 ex]
  apply agree hk (center_cy ..) (band_cy ..)
  intro i hi
  rw [band_at hi,center_single hk hk hi]
  simp

theorem Lane.slot {b : Branch k} {a z : Fin q} (h : Lane r P b)
    (eq : r+1+i=b.entry 2) :
    vertex k (rot (start k r z a) i) (rot (b.node 2 z a) (b.entry 2)) := by
  rw [start,rot_add,eq,← h.origin]
  exact b.chain_slot _ _ h.2.1 (by decide) (by have := b.wide; unfold Branch.depth; split <;> omega)

theorem start_binary (z a : α) (k r j i : Nat) :
    rot (start k r z a) j i=z ∨ rot (start k r z a) j i=a := by
  simp only [start,band,rot,run,canon]
  split <;> simp

theorem start_lit (hi : r<k) (jlt : j<k) (ne : a≠z)
    (lt : r+1+j<k ∨ k+r≤r+1+j) : rot (start k r z a) j 0 ≠ z := by
  rw [start,rot_add,rot,Nat.add_zero]
  rcases lt with g|g
  · rw [band_at g,if_neg (by omega : ¬r+1+j<r)]
    exact ne
  rw [← (band_cy ..).coord (r+1+j),Nat.mod_eq_sub_mod (by omega : k≤r+1+j),
    Nat.mod_eq_of_lt (by omega : r+1+j-k<k),band_at (by omega : r+1+j-k<k),
    if_neg (by omega : ¬r+1+j-k<r)]
  exact ne
end

/-! ## Assembling all branches of a frame -/

section
variable {k r q p i j n : Nat} {P : Nat → Nat}
variable {z a : Fin q} {bs cs all : List (Branch k)} {b : Branch k}
variable {f : Slots (Fin q)} {t s : Walk (Fin q)} {x y : Word (Fin q)}

def Owned (bs : List (Branch k)) (z a : Fin q) (y : Word (Fin q)) :=
  ∃ b∈bs, b.Uses z a y

def BranchCover (bs : List (Branch k)) (s : Walk (Fin q)) :=
  ∀ b∈bs, ∀ x, Least x b.d → x∈s

theorem BranchCover.sub (h : BranchCover bs t) (inc : t ⊆ s) : BranchCover bs s :=
  fun b m x e => inc (h b m x e)

theorem Owned.separate (ne : a≠z) (left : Owned bs z a x) (right : Owned cs z a x)
    (disj : ∀ b∈bs, ∀ g∈cs, b.d≠g.d) : False := by
  obtain ⟨b,m,h⟩ := left
  obtain ⟨g,n,e⟩ := right
  exact disj b m g n (Branch.Uses.identify ne h e)

theorem Owned.not_simple (ne : a≠z) (left : Owned bs z a x) (right : Simple k x) : False := by
  obtain ⟨_,_,h⟩ := left
  exact h.not_simple ne right

theorem Owned.sub (h : Owned bs z a x) (inc : bs ⊆ cs) : Owned cs z a x := by
  obtain ⟨b,m,g⟩ := h
  exact ⟨b,inc m,g⟩

theorem Placed.early (h : Placed r all bs P z a p f) (prog : Program k r P p bs)
    (lt : k≤r+1+i) : f i=[] := by
  rcases h.inside i with ok|⟨b,m,e,_⟩
  · exact ok
  have := (prog.lane m).entry.2.1
  omega

theorem Placed.clean (h : Placed r all bs P z a p f) (ne : a≠z)
    (hr : r<k) (le : r+1+n≤k) :
    Clean k z a (Ban all z a) p (weave (start k r z a) f n) := by
  intro s tr i x pos
  obtain ⟨j,hj,⟨l,rfl,atL⟩|⟨_,rfl⟩⟩ := pos.weave_view
  · rcases h.inside j with nil|⟨_,_,_,u⟩
    · have := atL.mem; rw [nil] at this; contradiction
    rw [← Nat.add_assoc]
    exact u.safe _ ((weave_trace _ f hj).1.trans tr) _ _ atL
  exact Checked.binary (fun i _ => start_binary ..) (start_lit hr (by omega) ne (Or.inl (by omega)))

theorem Placed.pool (h : Placed r all bs P z a p f) (_prog : Program k r P p bs)
    (uniq : Unique all) (inc : bs ⊆ all) (ne : a≠z) (lo : 0<r) (hi : r<k) :
    Pool k (weave (start k r z a) f k) := by
  apply weave_pool (start_least ne lo hi)
  · intro i _
    rcases h.inside i with nil|⟨_,_,_,u⟩
    · rw [nil]; exact ⟨by simp,by simp,by simp⟩
    exact u.pool
  · intro i j lt _ y a1 a2
    rcases h.inside i with nil|⟨b,m,e,u⟩
    · rw [nil] at a1; contradiction
    rcases h.inside j with nil|⟨c,n,g,v⟩
    · rw [nil] at a2; contradiction
    have eq := Branch.Uses.identify ne (u.uses (by decide) ne a1) (v.uses (by decide) ne a2)
    have id := uniq b (inc m) c (inc n) eq
    subst c; omega
  intro i _ y mem other
  rcases h.inside i with nil|⟨_,_,_,u⟩
  · rw [nil] at mem; contradiction
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp other
  exact (u.uses (by decide) ne mem).not_simple ne ((start_simple ne lo hi).turn (by omega) _)

theorem Placed.path (h : Placed r all bs P z a p f) (prog : Program k r P p bs) :
    Path k (start k r z a) (weave (start k r z a) f k) (start k r z a) := by
  have hx := (band_cy k r z a).rotated (r+1)
  change Cyclic k (start k r z a) at hx
  have g : ∀ i, i<k → Path k (rot (start k r z a) i) (f i) (rot (start k r z a) i) := by
    intro i _
    rcases h.inside i with nil|⟨b,m,e,u⟩
    · rw [nil]; exact vertex.refl _ _
    exact u.path.rebase ((prog.lane m).slot e)
  have := weave_path _ _ g
  rwa [hx] at this

structure Frame (r : Nat) (all bs : List (Branch k)) (P : Nat → Nat)
    (z a : Fin q) (p : Nat) (t s : Walk (Fin q)) : Prop where
  pool : Pool k s
  path : Path k (start k r z a) s (start k r z a)
  cov : BranchCover bs s
  src : ∀ x∈s, (Simple k x ∧ mass k z x=k-r ∧ ∀ j, x j=z ∨ x j=a) ∨ Owned bs z a x
  delayEq : t.length%k=(k-(r+1)+delay P bs)%k
  safe : Clean k z a (Ban all z a) p t
  prev : 0<k-(r+1) → At t (t.length-1) (rot (band k r z a) (k-1))

theorem Placed.frame (h : Placed r all bs P z a p f) (prog : Program k r P p bs)
    (uniq : Unique all) (inc : bs ⊆ all) (ne : a≠z) (lo : 0<r) (hi : r<k) :
    Frame r all bs P z a p (weave (start k r z a) f (k-(r+1)))
      (weave (start k r z a) f k) := by
  refine ⟨h.pool prog uniq inc ne lo hi,h.path prog,?_,?_,?_,h.clean ne hi (by omega),?_⟩
  · intro b m x g
    obtain ⟨i,e,u⟩ := h.every b m
    have := (prog.lane m).entry.2.1
    exact weave_mem.mpr (Or.inl ⟨i,by omega,u.every x g⟩)
  · intro x mem
    rcases weave_mem.mp mem with ⟨i,_,v⟩|v
    · rcases h.inside i with nil|⟨b,m,_,u⟩
      · rw [nil] at v; contradiction
      exact Or.inr ⟨b,m,u.uses (by decide) ne v⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp v
    refine Or.inl ⟨(start_simple ne lo hi).turn (by omega) _,?_,fun i => start_binary ..⟩
    rw [start_run (by omega : r≤k) (by omega),rot_add,mass_rot (run_cyc ..)]
    exact mass_run ne (by omega)
  · rw [weave_size]
    exact sum_mod rfl (h.count _ (by omega))
  intro pos
  let j := k-(r+1)-1
  have e : j+1=k-(r+1) := Nat.sub_add_cancel pos
  have g := (weave_trace (start k r z a) f (by omega : j<k-(r+1))).2
  rw [start,rot_add,show r+1+j=k-1 by omega,e] at g
  rw [weave_size,show k-(r+1)+waitFor f (k-(r+1))-1=j+waitFor f (k-(r+1)) by omega]
  exact g
end

/-! ## The last steps of S and H -/

section
variable {q k r n p i : Nat} {P : Nat → Nat} {z a : Fin q} {bs all : List (Branch k)}
variable {f : Slots (Fin q)} {s t u : Walk (Fin q)} {x : Word (Fin q)}

theorem Placed.split_one (h : Placed r all bs P z a p f) (prog : Program k r P p bs)
    (endp : k≤r+1+n) :
    weave (start k r z a) f (n+1)=weave (start k r z a) f n ++ [rot (band k r z a) (r+1+n)] := by
  rw [weave,h.early prog endp,List.nil_append,start,rot_add]

theorem Placed.short (h : Placed r all bs P z a p f) (prog : Program k r P p bs)
    (hr : r<k) :
    weave (start k r z a) f k=weave (start k r z a) f (k-1) ++ [run k z a (k-r)] := by
  have hk : 0<k := by omega
  conv => lhs; arg 3; rw [← Nat.sub_add_cancel hk]
  rw [weave,h.early prog (by omega),List.nil_append,start_last (by omega) hk]

theorem h_frame (hk : 2<k) (ne : a≠z) (sz : Sizes q P)
    (prog : Program k 1 P p bs) (uniq : Unique all) (inc : bs ⊆ all) :
    ∃ t, Frame 1 all bs P z a p t ((t++[band k 1 z a])++[run k z a (k-1)]) := by
  obtain ⟨f,h⟩ := place ne sz prog (fun _ m => inc m)
  have e := h.frame prog uniq inc ne (by decide) (by omega)
  rw [h.short prog (by omega),show k-1=k-(1+1)+1 by omega] at e
  rw [h.split_one prog (by omega),show 1+1+(k-(1+1))=k by omega,band_cy] at e
  rw [show k-(1+1)+1=k-1 by omega] at e
  exact ⟨_,e⟩

theorem s_frame (hk : 2<k) (ne : a≠z) (sz : Sizes q P)
    (prog : Program k 2 P p bs) (uniq : Unique all) (inc : bs ⊆ all) :
    ∃ t, Frame 2 all bs P z a p t
      ((t++[band k 2 z a,rot (band k 2 z a) 1])++[run k z a (k-2)]) := by
  obtain ⟨f,h⟩ := place ne sz prog (fun _ m => inc m)
  have e := h.frame prog uniq inc ne (by decide) (by omega)
  rw [h.short prog (by omega),show k-1=k-(2+1)+1+1 by omega] at e
  rw [h.split_one prog (by omega),h.split_one prog (by omega),
    show 2+1+(k-(2+1)+1)=k+1 by omega,show 2+1+(k-(2+1))=k by omega,← rot_add,band_cy,
    List.append_assoc _ [band k 2 z a] [rot (band k 2 z a) 1]] at e
  exact ⟨_,e⟩

theorem append_mem (v : Word (Fin q)) : v∈s++(t++u) ↔ v∈s++u ∨ v∈t := by
  simp only [List.mem_append]
  exact ⟨fun h => h.elim (fun a => .inl (.inl a))
    (fun b => b.elim Or.inr (fun c => .inl (.inr c))),
    fun h => h.elim (fun a => a.elim Or.inl (fun b => .inr (.inr b))) (fun c => .inr (.inl c))⟩

theorem Clean.one (good : ∀ s, Trace p [x] s → Checked k z a (Ban all z a) s p x) :
    Clean k z a (Ban all z a) p [x] := by
  intro s tr i y m
  have lt := m.lt
  simp at lt
  rw [show i=0 by omega,Nat.add_zero,← singleton_at m]
  exact good s tr

theorem clean_tail (ne : a≠z) (lo : 0<i) (hi : i<k) (p : Nat) :
    Clean k z a (Ban all z a) p [run k z a i] := by
  apply Clean.one
  intro _ _
  apply Checked.binary
  · intro j lt
    rw [run_at lt]
    split <;> simp
  rw [run_at (by omega : 0<k),if_pos lo]
  exact ne

theorem clean_h_zero (hk : 2<k) (ne : a≠z) (p : Nat) :
    Clean k z a (Ban all z a) p [band k 1 z a] := by
  have white : ∀ i, 1≤i → i<k → band k 1 z a i=a := by
    intro i h lt; rw [band_at lt,if_neg (by omega : ¬i<1)]
  apply Clean.one
  intro s _
  constructor
  · intro h
    exact False.elim (ne ((white (k-1) (by omega) (by omega)).symm.trans h))
  exact fun _ _ => Or.inr (Or.inl white)
end

/-! ## Paths to the nonzero constants -/

section
variable {q k i j p : Nat} {a z b c : Fin q} {s t u : Walk (Fin q)}
variable {x y : Word (Fin q)}

/-- A single nonconstant letter type attached at a constant vertex. -/
def StemWord (k : Nat) (a b : Fin q) (x : Word (Fin q)) :=
  Simple k x ∧ x≠const a ∧ ∀ i, x i=a ∨ x i=b

theorem StemWord.unique (h : StemWord k a b x) (g : StemWord k a c x) : b=c := by
  apply Classical.byContradiction
  intro ne
  apply h.2.1
  funext i
  rcases h.2.2 i with e|e
  · exact e
  rcases g.2.2 i with f|f
  · exact f
  exact False.elim (ne (e.symm.trans f))

theorem StemWord.pure (h : StemWord k a b x) (ne : a≠z) (nb : b≠z) : Pure z x := by
  intro i
  rcases h.2.2 i with e|e
  · exact e.symm ▸ ne
  exact e.symm ▸ nb

theorem mass_const (a : Fin q) (k : Nat) : mass k a (const a)=0 := by
  induction k with
  | zero => rfl
  | succ n ih => rw [mass_succ,if_pos (show const a n=a from rfl),Nat.add_zero]; exact ih

theorem StemWord.run_edge (ne : b≠a) (lo : 0<i) (hi : i<k)
    (h : x ∈ ring (rot (run k a b i) 1) k) :
    StemWord k a b x ∧ mass k a x = i := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  rw [rot_add]
  have weight : mass k a (rot (run k a b i) (1+j))=i := by
    rw [mass_rot (run_cyc ..)]
    exact mass_run ne (by omega)
  refine ⟨⟨(simple_run ne lo hi).turn (by omega) _,?_,?_⟩,weight⟩
  · intro eq
    rw [eq] at weight
    have zero := mass_const a k
    omega
  intro n
  simp only [rot,run,canon]
  split <;> simp

theorem Pool.cat (h : Pool k t) (g : Pool k u) (sep : ∀ x∈t, x∉u) : Pool k (t++u) :=
  Pool.add (l:=[]) g h sep

theorem entry_v (_hk : 0<k) (a b : Fin q) : vertex k (const a) (rot (run k a b 1) 1) := by
  have eq : run k a b 0=const a := by funext n; simp [run,canon,const]
  rw [← eq]
  exact run_vertex 0 k a b

structure Route (k : Nat) (a b : Fin q) (i : Nat) (s : Walk (Fin q)) : Prop where
  pool : Pool k s
  path : Path k (rot (run k a b i) 1) s (rot (run k a b i) 1)
  src : ∀ x∈s, StemWord k a b x ∧ i≤mass k a x
  endp : const b∈s
  count : s.length%k=1%k

theorem route (hk : 0<k) (ne : b≠a) (lo : 0<i) (hi : i≤k) :
    ∃ s, Route k a b i s := by
  suffices main : ∀ n i, 0<i → i+n=k → ∃ s, Route k a b i s from main (k-i) i lo (by omega)
  intro n
  induction n with
  | zero =>
    intro j _ e
    rw [show j=k by omega]
    have eq : rot (run k a b k) 1 = const b := by
      funext i
      simp [rot,run,canon,const,Nat.mod_lt _ hk]
    refine ⟨[const b],pool_one b k,by rw [eq]; exact path_one b k,?_,by simp,rfl⟩
    intro x m
    rw [List.mem_singleton.mp m]
    exact ⟨⟨simple_const ..,fun h => ne (congrFun h 0),fun _ => Or.inr rfl⟩,
      Nat.le_of_eq (mass_pure (x:=const b) (fun _ => ne) k).symm⟩
  | succ n ih =>
    intro j h e
    have up : j<k := by omega
    obtain ⟨u,g⟩ := ih (j+1) (by omega) (by omega)
    have full := (run_least ne h up).rotated 1
    have path := g.path.rebase (run_vertex j k a b)
    have last : rot (rot (run k a b j) 1) (k-1)=run k a b j := by
      rw [rot_add,show 1+(k-1)=k by omega,run_cyc]
    have miss : rot (run k a b j) 1 ∉ u := by
      intro m
      have := (g.src _ m).2
      have := (StemWord.run_edge ne h up full.base).2
      omega
    obtain ⟨s,v⟩ := splice full (by omega : k-1<k) g.pool (by rw [last]; exact path) miss
    refine ⟨s,v.pool,v.path,?_,(v.mem _).mpr (Or.inl g.endp),by rw [v.size,Nat.add_mod_left,g.count]⟩
    intro x m
    rcases (v.mem _).mp m with f|f
    · exact ⟨(g.src _ f).1,Nat.le_of_succ_le (g.src _ f).2⟩
    have ⟨sw,weight⟩ := StemWord.run_edge ne h up f
    exact ⟨sw,by omega⟩
end

/-! ## Joining these paths at the all-one vertex -/

section
variable {q k p : Nat} {z a b : Fin q} {xs : List (Fin q)}
variable {s t u : Walk (Fin q)} {x : Word (Fin q)}

structure Crown (k : Nat) (a : Fin q) (xs : List (Fin q)) (s : Walk (Fin q)) : Prop where
  pool : Pool k s
  path : Path k (const a) s (const a)
  count : s.length%k=(xs.length+1)%k
  all : ∀ b, b=a ∨ b∈xs → const b∈s
  src : ∀ x∈s, x=const a ∨ ∃ b∈xs, StemWord k a b x

theorem crown (hk : 0<k) (nd : xs.Nodup) (absent : a∉xs) : ∃ s, Crown k a xs s := by
  induction xs with
  | nil =>
    refine ⟨[const a],pool_one a k,path_one a k,rfl,?_,?_⟩
    · intro b g
      simp at g
      simp [g]
    exact fun _ e => Or.inl (List.mem_singleton.mp e)
  | cons b xs ih =>
    rw [List.nodup_cons] at nd
    rw [List.mem_cons,not_or] at absent
    obtain ⟨s,h⟩ := ih nd.2 absent.2
    obtain ⟨u,g⟩ := route hk (Ne.symm absent.1) (by decide : 0<1) hk
    have sep : ∀ x∈u, x∉s := by
      intro y m n
      have v := (g.src y m).1
      rcases h.src y n with f|⟨c,l,t⟩
      · exact v.2.1 f
      exact nd.1 ((v.unique t).symm ▸ l)
    refine ⟨u++s,g.pool.cat h.pool sep,(g.path.rebase (entry_v hk a b)).append h.path,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons,show xs.length+1+1=1+(xs.length+1) by omega]
      exact sum_mod g.count h.count
    · intro c m
      rw [List.mem_append]
      rcases m with f|f
      · exact Or.inr (h.all _ (Or.inl f))
      rcases List.mem_cons.mp f with rfl|l
      · exact Or.inl g.endp
      exact Or.inr (h.all _ (Or.inr l))
    intro y m
    rcases List.mem_append.mp m with e|e
    · exact Or.inr ⟨b,List.mem_cons_self,(g.src y e).1⟩
    rcases h.src y e with f|⟨c,l,t⟩
    · exact Or.inl f
    exact Or.inr ⟨c,List.mem_cons_of_mem _ l,t⟩

structure Canopy (k : Nat) (z a : Fin q) (s : Walk (Fin q)) : Prop where
  pool : Pool k s
  path : Path k (const a) s (const a)
  count : s.length%k=(q-1)%k
  all : ∀ b, b≠z → const b∈s
  src : ∀ x∈s, Simple k x ∧ Pure z x

def Others (z a : Fin q) (xs : List (Fin q)) :=
  xs.Nodup ∧ xs.length+2=q ∧ ∀ b, b∈xs ↔ b≠z ∧ b≠a

theorem others (ne : a≠z) : ∃ xs, Others z a xs := by
  let xs := ((List.finRange q).erase z).erase a
  have mem : ∀ b : Fin q, b ∈ List.finRange q := fun b =>
    List.mem_iff_getElem.mpr ⟨b.val,by simp,by simp⟩
  have nd := fin_nd q
  have first := nd.erase z
  have m : ∀ b, b∈(List.finRange q).erase z ↔ b≠z := by
    intro b
    rw [nd.mem_erase_iff]
    simp [mem]
  refine ⟨xs,first.erase a,?_,?_⟩
  · have l : 2≤q := by
      by_cases e : a.val=z.val
      · exact False.elim (ne (Fin.ext e))
      omega
    unfold xs
    rw [List.length_erase_of_mem ((m a).mpr ne),List.length_erase_of_mem (mem z),
      List.length_finRange]
    omega
  intro b
  unfold xs
  rw [first.mem_erase_iff,m,and_comm]

theorem canopy (hk : 0<k) (ne : a≠z) (o : Others z a xs) : ∃ s, Canopy k z a s := by
  obtain ⟨t,h⟩ := crown hk o.1 (show a∉xs by simp [o.2.2])
  refine ⟨t,h.pool,h.path,?_,?_,?_⟩
  · rw [h.count,show q-1=xs.length+1 by have := o.2.1; omega]
  · intro b e
    by_cases f : b=a
    · exact h.all b (Or.inl f)
    exact h.all b (Or.inr ((o.2.2 _).mpr ⟨e,f⟩))
  intro y e
  rcases h.src y e with eq|⟨b,m,v⟩
  · subst y; exact ⟨simple_const ..,fun _ => ne⟩
  exact ⟨v.1,v.pure ne ((o.2.2 b).mp m).1⟩
end

/-! ## The combined schedule and its total length modulo k -/

section
variable {q k p i j l u h w v : Nat} {P : Nat → Nat} {ds es : List Nat}
variable {bs cs : List (Branch k)}

theorem phase_first (hk : 0<k) (eq : p%k=i%k) : phase k i p=k-1 := by
  have hm := Nat.mod_lt p hk
  unfold phase offset
  rw [← Nat.mod_add_mod,← eq,show p%k+(k-1-p%k)=k-1 by omega,Nat.mod_eq_of_lt (by omega)]

theorem s_start (hk : 2<k) (e : (p+(k-2))%k=1%k) : p%k=3%k := by
  apply mod_cancel (by omega : k-2<k)
  rw [e,show 3+(k-2)=k+1 by omega,Nat.add_mod_left]

theorem after_body (le : i≤k) (start : p%k=(i+w)%k) (size : l%k=(k-i+v)%k) :
    (p+l)%k=(w+v)%k := by
  rw [sum_mod start size,show i+w+(k-i+v)=k+(w+v) by omega,Nat.add_mod_left]

theorem trigger (hk : 2<k) (sz : Sizes q P) (slots : OddSlots k ds)
    (prop : Proper k 1 i) : LaneTime k P i (phase k 2 (2+(ds.map P).sum)) := by
  have init : LaneTime k P i (phase k 2 2) := by
    rw [phase_first (by omega) rfl]
    exact LaneTime.init prop hk
  have six := slots.mult sz
  have dv := prop.2.2.1
  refine ⟨?_,?_,?_⟩
  · intro ex
    have f := prop.2.2.2
    rw [if_pos ex] at f
    contradiction
  · intro e
    subst i
    have g := phase_dvd (by omega : 0<k) dv (Nat.dvd_trans (by decide : 3 ∣ 6) six) 2 2
    exact (plus_mod g 1).trans (init.2.1 rfl)
  intro even
  have g := phase_dvd (by omega : 0<k) (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even) dv)
    (Nat.dvd_trans (by decide : 2 ∣ 6) six) 2 2
  exact (plus_mod g 1).trans (init.2.2 even)

theorem unique_list (nd : (bs.map Branch.d).Nodup) : Unique bs := by
  induction bs with
  | nil => intro _ e; contradiction
  | cons b bs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    intro g m h n e
    rcases List.mem_cons.mp m with rfl|mg
    · rcases List.mem_cons.mp n with rfl|mh
      · rfl
      exact False.elim (nd.1 (List.mem_map.mpr ⟨h,mh,e.symm⟩))
    rcases List.mem_cons.mp n with rfl|mh
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨g,mg,e⟩))
    exact ih nd.2 g mg h mh e

structure Schedule (k : Nat) (P : Nat → Nat) (bs cs : List (Branch k)) : Prop where
  odd : OddSlots k (bs.map Branch.d)
  whole : Divisors k (1::k::(bs++cs).map Branch.d)
  s : Program k 2 P 3 bs
  h : Program k 1 P (2+delay P bs) cs

theorem schedule (hk : 2<k) (sz : Sizes q P) : ∃ bs cs, Schedule k P bs cs := by
  obtain ⟨ds,s⟩ := agenda k 2 P
  obtain ⟨es,h⟩ := agenda k 1 P
  obtain ⟨bs,b,g⟩ := arrange (r:=2) (p:=3) sz s.order (fun _ => (s.mem _).mp)
    (fun d m => by
      rw [phase_first (by omega) (rfl : 3%k=3%k)]
      exact LaneTime.init ((s.mem d).mp m) hk)
  obtain ⟨cs,c,f⟩ := arrange (r:=1) (p:=2+(ds.map P).sum) sz h.order
    (fun _ => (h.mem _).mp) (fun d m => trigger hk sz s.odd ((h.mem d).mp m))
  refine ⟨bs,cs,by rw [b]; exact s.odd,?_,g,by rw [delay,b]; exact f⟩
  rw [List.map_append,b,c]
  exact whole hk s h

theorem Schedule.nd (g : Schedule k P bs cs) : ((bs++cs).map Branch.d).Nodup :=
  (List.nodup_cons.mp (List.nodup_cons.mp g.whole.1).2).2

theorem Schedule.unique (g : Schedule k P bs cs) : Unique (bs++cs) := unique_list g.nd

theorem Schedule.separate (g : Schedule k P bs cs) : ∀ b∈bs, ∀ c∈cs, b.d≠c.d := by
  have h := g.nd
  rw [List.map_append,List.nodup_append] at h
  intro b m c n
  exact h.2.2 _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem n)

theorem Schedule.size (g : Schedule k P bs cs) (hk : 0<k) (sz : Sizes q P) :
    (q^k)%k=(q+(delay P bs+delay P cs))%k := by
  have total := sz.total k hk _ g.whole
  simp only [List.map_cons,List.sum_cons,sz.one,List.map_append,List.sum_append_nat] at total
  rw [← total]
  unfold delay
  exact sum_mod rfl (by rw [← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd (sz.mult k hk),Nat.zero_add])
end

/-! ## Both S backups at their actual positions in H -/

section
variable {q k p i j n s h t : Nat} {P : Nat → Nat} {z a : Fin q}
variable {bs cs all : List (Branch k)} {u v : Walk (Fin q)}

theorem offset_eq (hk : 0<k) (i : Nat) : (offset k i+1+i)%k=0 := by
  have := Nat.mod_lt i hk
  rw [← Nat.add_mod_mod,offset,show k-1-i%k+1+i%k=k by omega,Nat.mod_self]

theorem offset_before (hk : 0<k) (pos : 0<i) (g : offset k i≠k-1) :
    0<offset k (i-1) := by
  have := Nat.mod_lt (i-1) hk
  have eq : (i-1+1)%k=i%k := by rw [Nat.sub_add_cancel pos]
  rw [← Nat.mod_add_mod] at eq
  unfold offset at *
  by_cases z : (i-1)%k+1=k
  · rw [z,Nat.mod_self] at eq; omega
  omega

theorem offset_next (hk : 0<k) (g : offset k (i+1)=0) : offset k i=1 ∨ k=1 := by
  have := Nat.mod_lt i hk
  unfold offset at *
  rw [← Nat.mod_add_mod] at g
  by_cases eq : i%k+1=k
  · rw [eq,Nat.mod_self] at g; omega
  rw [Nat.mod_eq_of_lt (by omega : i%k+1<k)] at g
  omega

theorem Schedule.backups (g : Schedule k P bs cs) (hk : 2<k) (hq : 0<q) (sz : Sizes q P)
    (start : s%k=delay P bs%k) (middle : h%k=(delay P bs+delay P cs)%k)
    (pos : 0<h) (len : n%k=(q-1)%k) :
    (offset k s=0 → 0<offset k (h-1)) ∧
    (offset k (s+1)=0 → 0<offset k (h+1+n)) := by
  have hp : 0<k := by omega
  have total : (q^k)%k=(q+h)%k := (g.size hp sz).trans (sum_mod rfl middle.symm)
  have eq : (offset k s+1+delay P bs)%k=0 := by
    rw [sum_mod (rfl : (offset k s+1)%k=(offset k s+1)%k) start.symm,offset_eq hp]
  have hub : (offset k h + q^k+1)%k=q%k := by
    rw [plus_mod (sum_mod (rfl : (offset k h)%k=(offset k h)%k) total) 1,
      show offset k h+(q+h)+1=offset k h+1+h+q by omega,← Nat.mod_add_mod,offset_eq hp,Nat.zero_add]
  have last : (h+1+n)%k=(q^k)%k := by
    rw [total,sum_mod (rfl : (h+1)%k=(h+1)%k) len,show h+1+(q-1)=q+h by omega]
  have endEq : (phase k 1 (h+1+n)+q^k)%k=0 := by
    rw [phase,Nat.mod_add_mod,sum_mod (rfl : (1+offset k (h+1+n))%k=(1+offset k (h+1+n))%k)
      last.symm,Nat.add_comm 1,offset_eq hp]
  obtain ⟨a,b⟩ := hub_backups sz hk g.odd (offset_spec hp s).1 (offset_spec hp h).1 eq hub endEq
  refine ⟨fun e => offset_before hp pos (a e),?_⟩
  intro e
  have neq := b ((offset_next hp e).resolve_right (by omega))
  by_cases zero : offset k (h+1+n)=0
  · exact False.elim (neq (by rw [phase,zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega : 1<k)]))
  omega

theorem backup_left (hk : 2<k) (pos : At u i (rot (band k 1 z a) (k-1)))
    (good : 0<offset k i) : HeadBackup k u (band k 2 z a) := by
  refine ⟨_,_,pos,good,?_⟩
  intro j lo hi
  rw [rot,show k-1+j=k+(j-1) by omega,show band k 1 z a (k+(j-1))=band k 1 z a (j-1) from congrFun (band_cy k 1 z a) (j-1),
    band_at (by omega : j-1<k), band_at hi]
  split <;> split <;> first | rfl | omega

theorem backup_right (hk : 2<k) (pos : At u i (run k z a (k-1)))
    (good : 0<offset k i) : HeadBackup k u (rot (band k 2 z a) 1) := by
  refine ⟨_,_,pos,good,?_⟩
  intro j lo hi
  rw [run_at hi,rot]
  by_cases last : j=k-1
  · rw [if_neg (by omega : ¬j<k-1),show 1+j=k+0 by omega,
      show band k 2 z a (k+0)=band k 2 z a 0 from congrFun (band_cy k 2 z a) 0,band_at (by omega : 0<k),if_pos (by decide : 0<2)]
  rw [if_pos (by omega : j<k-1),band_at (by omega : 1+j<k),if_neg (by omega : ¬1+j<2)]

theorem checked_s_zero (hk : 2<k) (ne : a≠z)
    (safe : offset k i=0 → HeadBackup k u (band k 2 z a)) :
    Checked k z a (Ban all z a) u i (band k 2 z a) := by
  have tail : ∀ j, 2≤j → j<k → band k 2 z a j=a := by
    intro j h lt
    rw [band_at lt,if_neg (by omega : ¬j<2)]
  constructor
  · intro bad
    exact False.elim (ne ((tail _ (by omega : 2≤k-1) (by omega)).symm.trans bad))
  exact fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨tail,safe⟩)))

theorem checked_s_one (hk : 2<k) (ne : a≠z)
    (safe : offset k i=0 → HeadBackup k u (rot (band k 2 z a) 1)) :
    Checked k z a (Ban all z a) u i (rot (band k 2 z a) 1) := by
  have mid : ∀ j, 0<j → j+1<k → rot (band k 2 z a) 1 j=a := by
    intro j lo hi
    rw [rot,band_at (by omega : 1+j<k),if_neg (by omega : ¬1+j<2)]
  have white : rot (band k 2 z a) 1 1≠z := by rw [mid 1 (by decide) (by omega)]; exact ne
  constructor
  · refine fun _ _ _ _ => ⟨?_,fun _ => Or.inl mid⟩
    intro j _
    simp only [rot,band,run,canon]
    split <;> simp
  intro _ lead
  have off : offset k i=0 := by
    by_cases p : 1≤offset k i
    · exact False.elim (white (lead 1 p))
    omega
  exact Or.inr (Or.inr (Or.inl ⟨white,safe off⟩))
end

/-! ## Inserting the nonzero constants before the last step of H -/

section
variable {q k p i j n : Nat} {P : Nat → Nat} {z a : Fin q}
variable {bs cs all : List (Branch k)} {u v t s : Walk (Fin q)} {x y : Word (Fin q)}

theorem At.head (x : Word (Fin q)) : At [x] 0 x := ⟨[],[],rfl,rfl⟩

theorem Hub.sub (h : Hub k z a t) (inc : t ⊆ s) : Hub k z a s :=
  fun x e f g => inc (h x e f g)

structure Upper (all bs : List (Branch k)) (z a : Fin q) (i p : Nat)
    (t : Walk (Fin q)) : Prop where
  pool : Pool k t
  path : Path k (rot (run k z a i) 1) t (rot (run k z a i) 1)
  cov : BranchCover bs t
  src : ∀ x∈t, (Simple k x ∧ i≤mass k z x) ∨ Owned bs z a x
  constants : ∀ b, b≠z → const b∈t
  hub : Hub k z a t
  safe : Clean k z a (Ban all z a) p t
  entry : rot (run k z a i) 1 ∈ t
  small : ∀ x∈t, Simple k x → mass k z x=1 → ∀ j, x j=z ∨ x j=a

structure Inner (all cs : List (Branch k)) (P : Nat → Nat) (z a : Fin q)
    (p : Nat) (s : Walk (Fin q)) : Prop extends Upper all cs z a (k-1) p s where
  marks : ∃ i n, 0<i ∧ i%k=(k-2+delay P cs)%k ∧ n%k=(q-1)%k ∧
    At s (i-1) (rot (band k 1 z a) (k-1)) ∧ At s (i+1+n) (run k z a (k-1))

theorem mark_hub (hk : 2<k) (mem : band k 1 z a∈t) : Hub k z a t := by
  intro x cy first tail
  have e : x=band k 1 z a := by
    apply agree (by omega : 0<k) cy (band_cy ..)
    intro i hi
    rw [band_at hi]
    split
    · rw [show i=0 by omega,first]
    exact tail _ (by omega) hi
  rwa [e]

theorem inner (hk : 2<k) (ne : a≠z) (sz : Sizes q P)
    (prog : Program k 1 P p cs) (uniq : Unique all) (inc : cs ⊆ all)
    (top : Canopy k z a u) :
    ∃ s, Inner all cs P z a p s := by
  have hp : 0<k := by omega
  obtain ⟨t,h⟩ := h_frame hk ne sz prog uniq inc
  let w := run k z a (k-1)
  let l := t++[band k 1 z a]
  let s := l++(u++[w])
  have prev := h.prev (by omega)
  have pos : 0<t.length := by have := prev.lt; omega
  have sep : ∀ x∈u, x∉l++[w] := by
    intro x m e
    obtain ⟨simpX,pure⟩ := top.src _ m
    rcases h.src _ e with ⟨_,wt,_⟩|owned
    · rw [mass_pure pure] at wt; omega
    exact owned.not_simple ne simpX
  have pool : Pool k s := h.pool.add top.pool sep
  have path : Path k (rot w 1) s (rot w 1) := by
    have link : vertex k w (const a) := by
      intro i hi
      rw [show w=run k z a (k-1) from rfl,run_at (by omega : i<k),if_pos (by omega : i<k-1)]
      rfl
    have wp := h.path.insert top.path link
    rw [start_run (by omega : 1≤k) hp] at wp
    exact wp
  have left : l++[w] ⊆ s := fun _ e => (append_mem _).mpr (Or.inl e)
  have right : u ⊆ s := fun _ e => (append_mem _).mpr (Or.inr e)
  have last : w∈s := left (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
  refine ⟨s,⟨pool,path,h.cov.sub left,?_,fun b e => right (top.all b e),?_,?_,
    pool.turns _ last 1,?_⟩,t.length,u.length,pos,h.delayEq,top.count,?_,?_⟩
  · intro x m
    rcases (append_mem (s:=l) (t:=u) (u:=[w]) x).mp m with e|e
    · exact (h.src _ e).imp_left (fun g => ⟨g.1,Nat.le_of_eq g.2.1.symm⟩)
    have ⟨sm,pure⟩ := top.src _ e
    exact Or.inl ⟨sm,by rw [mass_pure pure]; omega⟩
  · exact mark_hub hk (left (List.mem_append.mpr (Or.inl
      (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))))
  · have safe : Clean k z a (Ban all z a) p l :=
      h.safe.append (clean_h_zero hk ne _)
    apply safe.append
    apply Clean.append
    · exact Guarded (fun _ _ pos => (top.src _ pos.mem).2 _)
    exact clean_tail ne (by omega) (by omega) _
  · intro y m sm wt
    rcases (append_mem (s:=l) (t:=u) (u:=[w]) y).mp m with e|e
    · rcases h.src y e with ⟨_,_,letters⟩|o
      · exact letters
      exact False.elim (o.not_simple ne sm)
    rw [mass_pure (top.src y e).2] at wt; omega
  · exact (prev.front _).front _
  · change At (l++(u++[w])) _ w
    have f := ((At.head w).back u).back l
    simpa [l] using f
end

/-! ## Inserting H into S and checking both witnesses -/

section
variable {q k p i n : Nat} {P : Nat → Nat} {z a : Fin q}
variable {bs cs all : List (Branch k)} {u v t s : Walk (Fin q)} {x y : Word (Fin q)}

theorem checked_one (h : Checked k z a (Ban all z a) s p x)
    (g : At [x] i y) : Checked k z a (Ban all z a) s (p+i) y := by
  have lt := g.lt
  simp at lt
  rwa [show i=0 by omega,Nat.add_zero,← singleton_at g]

theorem clean_outer (hk : 2<k) (ne : a≠z) (sz : Sizes q P) (g : Schedule k P bs cs)
    (time : p%k=delay P bs%k) (h : Inner all cs P z a (p+2) u) :
    Clean k z a (Ban all z a) p
      ([band k 2 z a,rot (band k 2 z a) 1]++(u++[run k z a (k-2)])) := by
  obtain ⟨j,n,pos,len,size,left,right⟩ := h.marks
  have mid : (p+2+j)%k=(delay P bs+delay P cs)%k :=
    after_body (by omega : 2≤k) (by rw [plus_mod time,Nat.add_comm]) len
  have ⟨first,second⟩ := g.backups hk (by have := z.isLt; omega) sz time mid (by omega) size
  intro s tr i x m
  have child : Trace (p+2) u s := tr.right.left
  have prev := child left
  have last := child right
  rw [show p+2+(j-1)=p+2+j-1 by omega] at prev
  rw [show p+2+(j+1+n)=p+2+j+1+n by omega] at last
  rcases m.append with f|⟨l,eq,f⟩
  · change At ([band k 2 z a]++[rot (band k 2 z a) 1]) i x at f
    rcases f.append with e|⟨b,eq,e⟩
    · exact checked_one (checked_s_zero hk ne (fun z => backup_left hk prev (first z))) e
    rw [eq,List.length_singleton,← Nat.add_assoc]
    exact checked_one (checked_s_one hk ne (fun z => backup_right hk last (second z))) e
  rw [eq,← Nat.add_assoc]
  exact (h.safe.append (clean_tail ne (by omega) (by omega) _)) _ tr.right _ _ f

theorem outer (hk : 2<k) (ne : a≠z) (sz : Sizes q P) (g : Schedule k P bs cs)
    (time : p%k=3%k) (top : Canopy k z a v) :
    ∃ s, Upper (bs++cs) (bs++cs) z a (k-2) p s := by
  obtain ⟨t,h⟩ := s_frame hk ne sz (g.s.shift time) g.unique
    (fun _ e => List.mem_append.mpr (Or.inl e))
  have now : (p+t.length)%k=delay P bs%k := by
    have e := after_body (k:=k) (i:=3) (w:=0) (v:=delay P bs) (by omega) time h.delayEq
    rwa [Nat.zero_add] at e
  have go : (p+t.length+2)%k=(2+delay P bs)%k := by
    rw [plus_mod now,Nat.add_comm]
  obtain ⟨u,hu⟩ := inner hk ne sz (g.h.shift go) g.unique
    (fun _ e => List.mem_append.mpr (Or.inr e)) top
  let l := t++[band k 2 z a,rot (band k 2 z a) 1]
  let w := run k z a (k-2)
  let s := l++(u++[w])
  have sep : ∀ x∈u, x∉l++[w] := by
    intro x m e
    rcases h.src x e with ⟨sm,mass,_⟩|o
    · rcases hu.src x m with ⟨_,lt⟩|o
      · omega
      exact o.not_simple ne sm
    rcases hu.src x m with ⟨sm,_⟩|o'
    · exact o.not_simple ne sm
    exact o.separate ne o' g.separate
  have pool : Pool k s := h.pool.add hu.pool sep
  have path : Path k (rot w 1) s (rot w 1) := by
    have vtx : vertex k w (rot (run k z a (k-1)) 1) := by
      rw [show k-1=k-2+1 by omega]
      exact run_vertex _ _ _ _
    have wp := h.path.insert hu.path vtx
    rw [start_run (by omega : 2≤k) (by omega)] at wp
    exact wp
  have left : l++[w] ⊆ s := fun _ e => (append_mem _).mpr (Or.inl e)
  have right : u ⊆ s := fun _ e => (append_mem _).mpr (Or.inr e)
  have last : w∈s := left (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
  refine ⟨s,pool,path,?_,?_,fun b e => right (hu.constants b e),hu.hub.sub right,?_,
    pool.turns _ last 1,?_⟩
  · intro b m
    rcases List.mem_append.mp m with f|f
    · exact h.cov.sub left b f
    exact hu.cov.sub right b f
  · intro x m
    rcases (append_mem (s:=l) (t:=u) (u:=[w]) x).mp m with e|e
    · rcases h.src x e with ⟨sm,eq,_⟩|o
      · exact Or.inl ⟨sm,Nat.le_of_eq eq.symm⟩
      exact Or.inr (o.sub (fun _ a => List.mem_append.mpr (Or.inl a)))
    rcases hu.src x e with ⟨sm,le⟩|o
    · exact Or.inl ⟨sm,by omega⟩
    exact Or.inr (o.sub (fun _ a => List.mem_append.mpr (Or.inr a)))
  · unfold s l
    rw [List.append_assoc]
    exact h.safe.append (clean_outer hk ne sz g now hu)
  intro y m sm wt
  rcases (append_mem (s:=l) (t:=u) (u:=[w]) y).mp m with e|e
  · rcases h.src y e with ⟨_,_,letters⟩|o
    · exact letters
    exact False.elim (o.not_simple ne sm)
  exact hu.small y e sm wt
end

/-! ## Returning along the main path -/

section
variable {q k p i : Nat} {P : Nat → Nat} {z a : Fin q}
variable {bs cs all : List (Branch k)} {t s v : Walk (Fin q)}

theorem return_step (ne : a≠z) (lo : 0<i) (hi : i<k) (time : (p+i)%k=1%k)
    (h : Upper all all z a (i+1) (p+(k-1)) t) :
    ∃ s, Upper all all z a i p s := by
  have hp : 0<k := by omega
  let x := run k z a i
  let w := rot x 1
  have full := (run_least ne lo hi).rotated 1
  have miss : w∉t := by
    intro m
    have ⟨g,wt⟩ := StemWord.run_edge ne lo hi full.base
    rcases h.src w m with ⟨_,gt⟩|o
    · change mass k z w=i at wt
      omega
    exact o.not_simple ne g.1
  have endp : rot w (k-1)=x := by
    rw [show w=rot x 1 from rfl,rot_add,show 1+(k-1)=k by omega]
    exact run_cyc ..
  have u := h.path.rebase (run_vertex i k z a)
  obtain ⟨s,r⟩ := splice full (by omega : k-1<k) h.pool (by rw [endp]; exact u) miss
  have sub : t ⊆ s := fun _ m => (r.mem _).mpr (Or.inl m)
  refine ⟨s,r.pool,r.path,h.cov.sub sub,?_,fun b e => sub (h.constants b e),
    h.hub.sub sub,?_,(r.mem _).mpr (Or.inr full.base),?_⟩
  · intro y m
    rcases (r.mem _).mp m with g|g
    · exact (h.src _ g).imp_left (fun v => ⟨v.1,Nat.le_of_succ_le v.2⟩)
    have ⟨st,wt⟩ := StemWord.run_edge ne lo hi g
    exact Or.inl ⟨st.1,Nat.le_of_eq wt.symm⟩
  case refine_3 =>
    intro y m sm wt
    rcases (r.mem _).mp m with e|e
    · exact h.small y e sm wt
    exact (StemWord.run_edge ne lo hi e).1.2.2
  intro v tr n y m
  rcases r.view n y m with ⟨j,rfl,g⟩|⟨j,lt,eq,rfl⟩
  · rw [← Nat.add_assoc]
    exact h.safe _ (r.trace.trans tr) _ _ g
  by_cases later : j<k-1
  · rw [if_pos later,Nat.add_zero] at eq
    subst n
    apply Checked.lit
    rw [fixed_mark hp full.2.1,entry_letter lo hi time]
    exact ne
  have final : rot (rot (run k z a i) 1) j=x := by
    rw [show j=k-1 by omega]; exact endp
  rw [final]
  apply Checked.binary
  · intro r hr
    unfold x
    rw [run_at hr]; split <;> simp
  unfold x
  rw [run_at hp,if_pos lo]; exact ne

theorem upper_tour (hk : 2<k) (ne : a≠z) (sz : Sizes q P) (g : Schedule k P bs cs)
    (top : Canopy k z a v) (lo : 0<i) (hi : i≤k-2) (time : (p+i)%k=1%k) :
    ∃ s, Upper (bs++cs) (bs++cs) z a i p s := by
  suffices main : ∀ n i p, 0<i → i+n=k-2 → (p+i)%k=1%k →
      ∃ s, Upper (bs++cs) (bs++cs) z a i p s from main (k-2-i) i p lo (by omega) time
  intro n
  induction n with
  | zero =>
    intro j r _ e tim
    rw [show j=k-2 by omega] at tim ⊢
    exact outer hk ne sz g (s_start hk tim) top
  | succ n ih =>
    intro j r hj eq tim
    obtain ⟨t,h⟩ := ih (j+1) (r+(k-1)) (by omega) (by omega) (next_phase (by omega) tim)
    exact return_step ne hj (by omega) tim h
end

/-! ## The other single-letter seeds -/

section
variable {q k p i : Nat} {z a b : Fin q} {xs : List (Fin q)}
variable {bs : List (Branch k)} {t s v : Walk (Fin q)} {x : Word (Fin q)}

structure Singles (k : Nat) (z : Fin q) (xs : List (Fin q)) (s : Walk (Fin q)) : Prop where
  pool : Pool k s
  path : Path k (const z) s (const z)
  count : s.length%k=0
  src : ∀ x∈s, ∃ b∈xs, StemWord k z b x ∧ mass k z x=1
  includes : ∀ b∈xs, rot (run k z b 1) 1 ∈ s
  lit : ∀ p, p%k=0 → ∀ i x, At s i x → x (offset k (p+i)) ≠ z

theorem singles (hk : 1<k) (nd : xs.Nodup) (absent : z∉xs) :
    ∃ s, Singles k z xs s := by
  have hp : 0<k := by omega
  induction xs with
  | nil =>
    refine ⟨[],⟨by simp,by simp,by simp⟩,vertex.refl _ _,Nat.zero_mod _,by simp,by simp,?_⟩
    intro _ _ _ _ hit
    have := hit.mem
    contradiction
  | cons b xs ih =>
    rw [List.nodup_cons] at nd
    rw [List.mem_cons,not_or] at absent
    obtain ⟨t,h⟩ := ih nd.2 absent.2
    have ne : b≠z := Ne.symm absent.1
    let w := rot (run k z b 1) 1
    let s := ring w k
    have l : Least w k := (run_least ne (by decide : 0<1) hk).rotated 1
    have sep : ∀ x∈s, x∉t := by
      intro y m n
      obtain ⟨c,e,v,_⟩ := h.src y n
      have eq := (StemWord.run_edge ne (by decide) hk m).1.unique v
      exact nd.1 (eq.symm ▸ e)
    have path : Path k (const z) s (const z) := (l.loop k).rebase (entry_v hp z b)
    have len : s.length=k := ring_len _ _
    refine ⟨s++t,(ring_pool l.2.1 l).cat h.pool sep,path.append h.path,?_,?_,?_,?_⟩
    · rw [List.length_append,len,Nat.add_mod_left,h.count]
    · intro y m
      rcases List.mem_append.mp m with e|e
      · exact ⟨b,List.mem_cons_self,StemWord.run_edge ne (by decide) hk e⟩
      obtain ⟨c,d,g⟩ := h.src y e
      exact ⟨c,List.mem_cons_of_mem _ d,g⟩
    · intro c m
      rw [List.mem_append]
      rcases List.mem_cons.mp m with rfl|e
      · exact Or.inl l.base
      exact Or.inr (h.includes _ e)
    intro p phase i y pos
    rcases pos.append with e|⟨j,rfl,e⟩
    · have tim : (p+1)%k=1%k := by rw [← Nat.mod_add_mod,phase,Nat.zero_add]
      rw [At.ring_value (x:=w) (d:=k) e,fixed_mark hp l.2.1]
      exact fun eq => ne ((entry_letter (by decide) hk tim z b).symm.trans eq)
    rw [← Nat.add_assoc]
    exact h.lit _ (by rw [len,Nat.add_mod_right,phase]) _ _ e

theorem Singles.separate (h : Singles k z xs s) (o : Others z a xs)
    (u : Upper bs bs z a 1 p t) : ∀ x∈s, x∉t := by
  intro y m n
  obtain ⟨b,hb,g,wt⟩ := h.src y m
  have f : StemWord k z a y := ⟨g.1,g.2.1,u.small y n g.1 wt⟩
  exact ((o.2.2 b).mp hb).2 (g.unique f)

theorem Upper.nonzero (u : Upper bs bs z a 1 p t) (ne : a≠z) : const z∉t := by
  intro m
  rcases u.src _ m with ⟨_,wt⟩|o
  · rw [mass_const] at wt; omega
  exact o.not_simple ne (simple_const ..)

theorem seed_shape (hk : 0<k) (cy : Cyclic k x) (eq : replace k x z=const z) :
    x=rot (run k z (x (k-1)) 1) 1 := by
  apply agree hk cy ((run_cyc ..).rotated 1)
  intro j hj
  by_cases endp : j=k-1
  · subst j
    rw [end_rot (run_cyc ..) hk 0,run_at hk,if_pos (by decide : 0<1)]
  rw [rot,run_at (by omega : 1+j<k),if_neg (by omega : ¬1+j<1)]
  exact (replace_vertex _ x z j (by omega)).symm.trans (congrFun eq _)

theorem seeds_of_singles (hk : 0<k) (zero : const z∈s)
    (all : ∀ b, b≠z → rot (run k z b 1) 1∈s) (cy : Cyclic k x)
    (e : replace k x z=const z) : x∈s := by
  have eq := seed_shape hk cy e
  by_cases endp : x (k-1)=z
  · rw [endp] at eq
    have f : rot (run k z z 1) 1=const z := by
      funext i; simp [run,rot,canon,const]
    rw [eq,f]; exact zero
  rw [eq]; exact all _ endp
end

/-! ## Closing the core and deriving the all-orders theorem -/

section
variable {q k : Nat} {z a : Fin q} {xs : List (Fin q)} {P : Nat → Nat}
variable {bs cs : List (Branch k)} {s t u : Walk (Fin q)}

theorem short_words (g : Schedule k P bs cs) (cov : BranchCover (bs++cs) s)
    (constants : ∀ b, const b∈s) :
    ∀ x, Cyclic k x → ∀ d, Least x d → d<k → x∈s := by
  intro x cy d l lt
  by_cases one : d=1
  · subst d
    have eq : x=const (x 0) := funext (one_period l.2.1)
    rw [eq]; exact constants _
  have m := (g.whole.2 d).mpr ⟨l.1,l.divides cy⟩
  rw [List.mem_cons,List.mem_cons] at m
  obtain ⟨b,mem,e⟩ := List.mem_map.mp ((m.resolve_left one).resolve_left (by omega))
  exact cov b mem x (by rwa [e])

theorem assemble (hk : 2<k) (ne : a≠z) (g : Schedule k P bs cs) (o : Others z a xs)
    (h : Singles k z xs s) (u : Upper (bs++cs) (bs++cs) z a 1 s.length t) :
    Core k z a (Ban (bs++cs) z a) ((s++t)++[const z]) := by
  have hp : 0<k := by omega
  have zero : const z ∈ (s++t)++[const z] := by simp
  have left : s ⊆ (s++t)++[const z] :=
    fun _ e => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl e)))
  have right : t ⊆ (s++t)++[const z] :=
    fun _ e => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr e)))
  have sep : ∀ x∈s++t, x∉[const z] := by
    intro x m e
    rw [List.mem_singleton.mp e] at m
    rcases List.mem_append.mp m with f|f
    · obtain ⟨_,_,stem,_⟩ := h.src _ f
      exact stem.2.1 rfl
    exact u.nonzero ne f
  have good : Clean k z a (Ban (bs++cs) z a) 0 s :=
    Guarded (h.lit 0 (Nat.zero_mod _))
  have main : Clean k z a (Ban (bs++cs) z a) 0 (s++t) :=
    good.append (by rw [Nat.zero_add]; exact u.safe)
  have clean : Clean k z a (Ban (bs++cs) z a) 0 ((s++t)++[const z]) :=
    main.append (Clean.one (fun _ _ => Checked.loop ..))
  refine ⟨(h.pool.cat u.pool (h.separate o u)).cat (pool_one _ _) sep,
    (h.path.append (u.path.rebase (entry_v hp z a))).append (path_one z k),?_,?_,
    u.hub.sub right,clean.barriers,?_,clean.cases⟩
  · apply short_words g (u.cov.sub right)
    intro b
    by_cases f : b=z
    · rwa [f]
    exact right (u.constants b f)
  · intro y cy eq
    refine seeds_of_singles hp zero ?_ cy eq
    intro b nz
    by_cases f : b=a
    · rw [f]; exact right u.entry
    exact left (h.includes b ((o.2.2 b).mpr ⟨nz,f⟩))
  apply reservations hp ne g.unique
  intro x m
  rcases List.mem_append.mp m with f|f
  · rcases List.mem_append.mp f with e|e
    · obtain ⟨_,_,st,_⟩ := h.src _ e
      exact Or.inl st.1
    exact (u.src _ e).imp_left And.left
  rw [List.mem_singleton.mp f]
  exact Or.inl (simple_const ..)

/-- The main tour, including the proper-period groups and the auxiliary
    protection data. No layout or existence hypothesis is required. -/
theorem build_core (hk : 2<k) (ne : a≠z) :
    ∃ (F : Word (Fin q) → Prop) (s : Walk (Fin q)), Core k z a F s := by
  obtain ⟨P,sz⟩ := sizes ne
  obtain ⟨bs,cs,g⟩ := schedule hk sz
  obtain ⟨xs,o⟩ := others ne
  obtain ⟨v,top⟩ := canopy (by omega : 0<k) ne o
  obtain ⟨s,h⟩ := singles (by omega : 1<k) o.1 (show z∉xs by simp [o.2.2])
  have time : (s.length+1)%k=1%k := by rw [← Nat.mod_add_mod,h.count,Nat.zero_add]
  obtain ⟨t,u⟩ := upper_tour hk ne sz g top (by decide : 0<1) (by omega) time
  exact ⟨_,_,assemble hk ne g o h u⟩

/-- For every positive alphabet size and positive order, there is a
    cyclic de Bruijn edge table with a linearization on which the grid
    attracts every positive-length factor and is of minimum size. -/
theorem all_orders (hq : 0<q) (hk : 0<k) : Solved q k := by
  by_cases single : q=1
  · subst q; exact unary hk
  by_cases first : k=1
  · subst k; exact order_one hq
  by_cases second : k=2
  · subst k
    apply prime_order hq (by decide)
    intro d dv
    have := Nat.le_of_dvd (by decide : 0<2) dv
    have := Nat.pos_of_dvd_of_pos dv (by decide : 0<2)
    omega
  have big : 2<k := by omega
  let z : Fin q := ⟨0,hq⟩
  let a : Fin q := ⟨1,by omega⟩
  have ne : a≠z := by intro e; have := congrArg Fin.val e; simp [a,z] at this
  obtain ⟨_,_,h⟩ := build_core big ne
  exact core_optimal big ne h
end

/-! ## The word-level result on any bijectively numbered alphabet -/

section
variable {α : Type} {q k L n : Nat}

/-- Convert the positions of the grid to the one-based formula. -/
theorem grid_positions (hk : 0<k) (L i : Nat) :
    i ∈ grid L k ↔ ∃ j, 1≤j ∧ j≤L/k ∧ i+1=j*k := by
  constructor
  · intro m
    obtain ⟨j,v,rfl⟩ := List.mem_map.mp m
    refine ⟨j+1,by omega,List.mem_range.mp v,?_⟩
    exact Nat.sub_add_cancel (Nat.mul_pos (by omega) hk)
  rintro ⟨j,lo,hi,e⟩
  apply List.mem_map.mpr
  refine ⟨j-1,List.mem_range.mpr (by omega),?_⟩
  rw [point,Nat.sub_add_cancel lo,← e,Nat.add_sub_cancel]

theorem rename_covers (lab : Fin q → α)
    (inj : ∀ a b, lab a=lab b → a=b) (x : Word (Fin q)) (ms : List Nat) :
    Covers (lab ∘ x) L n ms ↔ Covers x L n ms := by
  constructor
  · intro h i bound
    obtain ⟨j,lt,same,hit⟩ := h i bound
    exact ⟨j,lt,fun r hr => inj _ _ (same r hr),hit⟩
  intro h i bound
  obtain ⟨j,lt,same,hit⟩ := h i bound
  exact ⟨j,lt,fun r hr => congrArg lab (same r hr),hit⟩

/-- Word-level statement on any finite alphabet with a bijective
    numbering. The start is position zero. The prefix of length L reads
    one circuit and then k-1 more symbols, including when q=1. -/
theorem all_alphabets (hq : 0<q) (hk : 0<k) (lab : Fin q → α)
    (inj : ∀ a b, lab a=lab b → a=b) (onto : ∀ a, ∃ b, lab b=a) :
    let N := q^k
    let L := N+k-1
    let G := grid L k
    ∃ T : Word α,
      Cyclic N T ∧
      (∀ w : Word α, ∃ i, i<N ∧ (∀ r, r<k → T (i+r)=w r) ∧
        ∀ j, j<N → (∀ r, r<k → T (j+r)=w r) → j=i) ∧
      G.Nodup ∧ (∀ m∈G, m<L) ∧
      (∀ i, i∈G ↔ ∃ j, 1≤j ∧ j≤L/k ∧ i+1=j*k) ∧
      (∀ b, G.length≤b ↔ N≤b*k) ∧
      (∀ n, 0<n → Covers T L n G) ∧
      (∀ ms, Covers T L k ms → G.length≤ms.length) := by
  dsimp only
  obtain ⟨E,overlap,exactly,nd,count,valid,all,minimal⟩ := all_orders hq hk
  have pos : 0<q^k := Nat.pow_pos hq
  let x := stream E (q^k)
  refine ⟨lab ∘ x,?_,?_,nd,valid,grid_positions hk _,?_,?_,?_⟩
  · funext i
    simp only [rot,Function.comp_apply,x,stream,Nat.add_mod_left]
  · intro w
    let v : Word (Fin q) := fun r => Classical.choose (onto (w r))
    have back : ∀ r, lab (v r)=w r := fun r => Classical.choose_spec (onto (w r))
    obtain ⟨i,hi,matchI⟩ := exactly.1 v
    refine ⟨i,hi,?_,?_⟩
    · intro r hr
      change lab (stream E (q^k) (i+r))=w r
      rw [read_edge pos overlap hi hr,matchI r hr,back]
    intro j hj matchJ
    apply exactly.2 j i hj hi
    intro r hr
    apply inj
    rw [matchI r hr,back,← read_edge pos overlap hj hr]
    exact matchJ r hr
  · intro b
    rw [count]
    exact capacity hk
  · intro n hn
    exact (rename_covers lab inj x _).mpr (all n hn)
  exact fun ms h => minimal ms ((rename_covers lab inj x _).mp h)
end

/-! ## Kernel dependencies -/

#print axioms Plan.with_rule
#print axioms Cluster.identify
#print axioms Cluster.no_triple
#print axioms Ordinary.no_pair
#print axioms Ordinary.no_triple
#print axioms plain_row
#print axioms regular_distinct
#print axioms paired_cluster
#print axioms triple_cluster
#print axioms Branch.Uses.identify
#print axioms reservations
#print axioms Ticket.backup
#print axioms splice
#print axioms Branch.group
#print axioms negative_extra
#print axioms Cluster.end_recovery
#print axioms Branch.node_id
#print axioms Branch.load
#print axioms arrange
#print axioms Placed.frame
#print axioms s_frame
#print axioms canopy
#print axioms schedule
#print axioms Schedule.backups
#print axioms inner
#print axioms outer
#print axioms upper_tour
#print axioms singles
#print axioms assemble
#print axioms build_core
#print axioms all_orders
#print axioms grid_positions
#print axioms all_alphabets

end Attractors.Join
