import TwoRule

namespace Abuku
open PowerCuts

/-- Number of proper cuts into distinct Ulam words, for arbitrary middle length
    at least two. The three actual run lengths are a+1, m+2, b+1. -/
theorem arbitrary_middle_cuts (a m b : Nat) :
    (cutsUsing isUlam (threeBlock (a+1) (m+2) (b+1))).length =
      (if isUlam (threeBlock a (m+2) (b+1)) then 1 else 0) +
      prefixCount (hit m a b) (m+1) +
      (if isUlam (threeBlock (a+1) (m+2) b) then 1 else 0) := by
  rw [threeBlock_cut_count]
  dsimp only
  have hfirst := threeBlock_first a (m+2) (b+1) (by omega)
  have hlast := threeBlock_last (a+1) (m+2) b (by omega)
  simp only [hfirst,
    show a+m+b+2 = (a+1)+(m+2)+b-1 by omega,
    hlast]
  congr 2
  apply prefix_congr
  intro i hi
  exact middle_value twoBlock_verified a m b i (by omega)

theorem arbitrary_middle_iff (a m b : Nat) :
    isUlam (threeBlock (a+1) (m+2) (b+1)) = true ↔
      (if isUlam (threeBlock a (m+2) (b+1)) then 1 else 0) +
      prefixCount (hit m a b) (m+1) +
      (if isUlam (threeBlock (a+1) (m+2) b) then 1 else 0) = 1 := by
  rw [isUlam_iff_one_cut _ (by simp [threeBlock]; omega), arbitrary_middle_cuts]

#print axioms arbitrary_middle_iff

/-- Evaluate the three-run word with middle length m+2 by recursion on the
    two outside lengths, using the two-run criterion at the boundary. -/
def threeRunTest (m : Nat) : Nat → Nat → Bool
  | 0, 0 => false
  | 0, b+1 => (m+1) &&& b == 0
  | a+1, 0 => a &&& (m+1) == 0
  | a+1, b+1 =>
    ((if threeRunTest m a (b+1) then 1 else 0) +
      prefixCount (hit m a b) (m+1) +
      (if threeRunTest m (a+1) b then 1 else 0)) == 1
termination_by a b => a+b

theorem threeRunTest_correct (m a b : Nat) :
    threeRunTest m a b = isUlam (threeBlock a (m+2) b) := by
  apply Bool.eq_iff_iff.mpr
  cases a with
  | zero =>
    cases b with
    | zero => simp [threeRunTest, threeBlock, isUlam_run]
    | succ b =>
      rw [threeRunTest, beq_iff_eq]
      simpa [threeBlock] using (twoBlock_verified true (m+1) b).symm
  | succ a =>
    cases b with
    | zero =>
      rw [threeRunTest, beq_iff_eq]
      simpa [threeBlock] using (twoBlock_verified false a (m+1)).symm
    | succ b =>
      rw [threeRunTest, beq_iff_eq, arbitrary_middle_iff,
        threeRunTest_correct m a (b+1), threeRunTest_correct m (a+1) b]
termination_by a+b

/-- The naive extension of the published remainder criterion to m=3 fails. -/
theorem middle_three_counterexample :
    isUlam (threeBlock 1 3 3) = false ∧ (threeBlock 1 3 3).length % 3 = 1 := by
  decide

#print axioms threeRunTest_correct
#print axioms middle_three_counterexample
end Abuku
