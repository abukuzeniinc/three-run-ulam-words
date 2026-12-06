import Mathlib.Data.Nat.Prime.Basic
namespace Abuku
/-- r and s are the low three bits of a-1 and b-1. -/
def eightCuts (r s : Fin 8) : Nat :=
  (if (r.val + s.val) % 8 = 0 then 2 else 0) +
    ((List.range 7).filter fun j =>
      ((r.val &&& j) == 0) && ((s.val &&& (6-j)) == 0)).length

theorem eight_cut_table : ∀ r s : Fin 8, eightCuts r s = 1 ↔
    (r.val + s.val + 2) % 8 = 1 := by decide
#print axioms eight_cut_table
end Abuku
