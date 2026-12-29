import CompositeTours
import OrderFour
import OrderSix
import Obstruction

/-! Public statements with the cycle and cut quantifiers made explicit. -/
namespace Study
open SupportTours

theorem results :
    (∀ q k, 0 < q → 0 < k → Attractors.Join.Solved q k) ∧
    (∀ q, 3 ≤ q → ∃ C : W, C.length = q^4 ∧
      ∀ s, s < q^4 → Optimal q 4 (linear C s 4)) ∧
    (∀ q, 3 ≤ q → ∃ C : W, C.length = q^6 ∧
      Occurs (linear C 0 6) 0 [0,0,0,0,0,0] ∧ Optimal q 6 (linear C 0 6)) ∧
    (∃ C : W, C.length = 27 ∧ ∀ s, s < 27 →
      DeBruijn 3 3 (linear C s 3) ∧
      ∀ M : W, M.length ≤ 9 → ¬ Attractor (ordinary 3) (linear C s 3) M) :=
  ⟨fun _ _ => Attractors.Join.all_orders,
   fun q h => ⟨OrderFour.tour q, OrderFour.orderFour q h⟩,
   fun q h => ⟨OrderSix.tour q, OrderSix.orderSix q h⟩,
   ⟨Obstruction.cycle, rfl, Obstruction.ternary⟩⟩

#print axioms Attractors.Join.all_alphabets
#print axioms results
end Study
