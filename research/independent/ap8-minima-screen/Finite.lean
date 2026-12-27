import Std

namespace Batch5Finite

private def S8 : List Nat :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155,
   159, 167, 191, 207, 223, 231, 239, 251, 255]

private def ap8 (d : Nat) : Bool :=
  S8.any (fun r => (List.range 8).all (fun j => S8.contains ((r + j * d) % 256)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ap8_exact :
    ∀ d : Nat, d < 256 → d % 4 = 0 → (ap8 d = true ↔ d % 64 = 0) := by
  decide

#print axioms Batch5Finite.ap8_exact

end Batch5Finite
