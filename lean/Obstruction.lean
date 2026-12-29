import SupportTours

/-! At equality there is no freedom to move a mark off the grid.
    The ternary example uses the same linear words as the fixed-order proofs. -/

namespace Obstruction
open SupportTours

theorem separated {k b : Nat} {ms : List Nat} {f : Nat → Nat}
    (sep : ∀ i j, i < j → f i + k ≤ f j)
    (hits : ∀ i, i < b → Hit ms (f i) k) : b ≤ ms.length := by
  induction b generalizing ms with
  | zero => omega
  | succ b ih =>
    obtain ⟨p,hp,lo,_⟩ := hits b (by omega)
    have smaller : b ≤ (ms.erase p).length := by
      apply ih
      intro i hi
      obtain ⟨u,hu,left,right⟩ := hits i (by omega)
      have := sep i b hi
      exact ⟨u,(List.mem_erase_of_ne (by omega : u ≠ p)).mpr hu,left,right⟩
    rw [List.length_erase_of_mem hp] at smaller
    have := List.length_pos_of_mem hp
    omega

/-- A mark off the grid can be avoided by b disjoint windows. -/
theorem rigid {k b : Nat} {ms : List Nat} (hk : 0 < k)
    (count : ms.length ≤ b) (hits : ∀ i, i < b*k → Hit ms i k) :
    ∀ p ∈ ms, p%k = k-1 := by
  intro p hp
  apply Classical.byContradiction
  intro bad
  let f := fun i => if i < p/k then i*k else i*k+(k-1)
  have sep : ∀ i j, i < j → f i + k ≤ f j := by
    intro i j h
    have mul := Nat.mul_le_mul_right k h
    rw [Nat.succ_mul] at mul
    unfold f
    split <;> split <;> omega
  have small : b ≤ (ms.erase p).length := by
    apply separated sep
    intro i hi
    have mul := Nat.mul_le_mul_right k hi
    rw [Nat.succ_mul] at mul
    obtain ⟨u,hu,left,right⟩ := hits (f i) (by unfold f; split <;> omega)
    have ne : u ≠ p := by
      have := Nat.div_add_mod' p k
      have := Nat.mod_lt p hk
      unfold f at left right
      by_cases h : i < p/k
      · have lower := Nat.mul_le_mul_right k h
        rw [Nat.succ_mul] at lower
        rw [if_pos h] at right
        omega
      · have upper := Nat.mul_le_mul_right k (Nat.le_of_not_gt h)
        rw [if_neg h] at left
        omega
    exact ⟨u,(List.mem_erase_of_ne ne).mpr hu,left,right⟩
  rw [List.length_erase_of_mem hp] at small
  have := List.length_pos_of_mem hp
  omega

theorem all_windows {q k : Nat} {T M : W} (db : DeBruijn q k T)
    (attr : Attractor (sharp k) T M) : ∀ i, i+k ≤ T.length → Hit M i k := by
  intro i hi
  have len : (window T i k).length = k := by simp [window]; omega
  obtain ⟨j,⟨hj,pr⟩,hit⟩ := attr (window T i k) len i
    ⟨by omega, List.take_prefix _ _⟩
  rw [len] at hit hj
  have eq : window T i k = window T j k := by
    have := List.prefix_iff_eq_take.mp pr
    rwa [len] at this
  have diff : ∀ a b, a+k ≤ T.length → b+k ≤ T.length → a < b →
      window T a k ≠ window T b k := by
    intro a b ha hb lt
    have h := List.pairwise_iff_getElem.mp db.once a b
      (by simp [windows]; omega) (by simp [windows]; omega) lt
    simpa [windows] using h
  have : i = j := by
    by_cases h : i < j
    · exact False.elim (diff i j hi hj h eq)
    by_cases h' : j < i
    · exact False.elim (diff j i hj hi h' eq.symm)
    omega
  exact this.symm ▸ hit

def cycle : W := [0,0,0,2,2,2,0,2,1,2,2,1,0,1,2,0,1,0,0,1,1,1,2,1,1,0,2]

def missing (s : Nat) : W :=
  if s%3 = 0 then [0,1] else if s%3 = 1 then [2,1] else [2,0]

def checkCut (s : Nat) : Bool :=
  let T := linear cycle s 3
  ((language 3 3).all (fun w => (windows T 3).contains w)) &&
    ((windows T 2).contains (missing s)) &&
    ((List.range 28).all fun i => decide (window T i 2 = missing s → i%3 = 0))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem table : (List.range 27).all checkCut = true := by decide +kernel

/-- No unfolding of this cycle has a 3-attractor with at most nine marks,
    even if marks can be placed arbitrarily. -/
theorem ternary (s : Nat) (hs : s < 27) :
    let T := linear cycle s 3
    DeBruijn 3 3 T ∧ ∀ M : W, M.length ≤ 9 → ¬ Attractor (ordinary 3) T M := by
  let T := linear cycle s 3
  have len : T.length = 29 := linear_length (t:=cycle) (n:=3) (by decide) s
  have h := List.all_eq_true.mp table s (List.mem_range.mpr hs)
  change checkCut s = true at h
  simp only [checkCut, Bool.and_eq_true, List.all_eq_true, List.contains_iff,
    List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨all,occ⟩,miss⟩ := h
  have db : DeBruijn 3 3 T := by
    apply deBruijn_of_all (by decide) len (by decide)
    intro w hw ov
    exact (mem_windows.mp (all w (lang_mem.mpr ⟨hw,ov⟩))).2
  refine ⟨db,?_⟩
  intro M count good
  have sharpHit : Attractor (sharp 3) T M := by
    intro w hw
    change w.length = 3 at hw
    exact good w (by unfold ordinary; omega)
  have fixed := rigid (k:=3) (by decide) count
    (fun i hi => all_windows db sharpHit i (by omega))
  obtain ⟨el,i,hi⟩ := mem_windows.mp occ
  obtain ⟨j,⟨hj,pre⟩,p,hp,lo,up⟩ :=
    good (missing s) (by unfold ordinary; omega) i hi
  rw [el] at hj up
  have eq := List.prefix_iff_eq_take.mp pre
  rw [el] at eq
  have := miss j (by change j+2 ≤ T.length at hj; omega) eq.symm
  have := fixed p hp
  omega

#print axioms rigid
#print axioms ternary
end Obstruction
