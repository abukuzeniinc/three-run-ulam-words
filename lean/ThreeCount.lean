import ThreeCuts
import PairCount

namespace Abuku
open PowerCuts

theorem prefix_split (f : Nat → Nat) (a b : Nat) :
    prefixCount f (a+b) = prefixCount f a + prefixCount (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [prefixCount]
  | succ b ih => rw [Nat.add_succ, prefixCount, ih, prefixCount, Nat.add_assoc]

theorem prefix_zero {f : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = 0) :
    prefixCount f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixCount, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem prefix_range (p : Nat → Bool) (n : Nat) :
    ((List.range n).filter p).length = prefixCount (fun i => if p i then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.filter_append, List.length_append, ih, prefixCount]
    cases h : p n <;> simp [h]

theorem prefix_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) :
    prefixCount f n = prefixCount g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixCount, prefixCount, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem cut_length_prefix (w : Word) :
    (cutsUsing isUlam w).length =
      prefixCount (fun t => if t ∈ cutsUsing isUlam w then 1 else 0) (w.length-1) := by
  unfold cutsUsing
  rw [prefix_range]
  apply prefix_congr
  intro i hi
  simp [List.mem_filter, hi]

/-- Lengths a+1, m+2, b+1 guarantee distinct endpoint cuts. -/
theorem threeBlock_cut_count (a m b : Nat) :
    let w := threeBlock (a+1) (m+2) (b+1)
    let C := fun t => if t ∈ cutsUsing isUlam w then 1 else 0
    (cutsUsing isUlam w).length =
      C 0 + prefixCount (fun i => C (a+1+i)) (m+1) + C (a+m+b+2) := by
  dsimp only
  let w := threeBlock (a+1) (m+2) (b+1)
  let C := fun t : Nat => if t ∈ cutsUsing isUlam w then 1 else 0
  change (cutsUsing isUlam w).length = C 0 + prefixCount _ (m+1) + C _
  rw [cut_length_prefix]
  change prefixCount C (w.length-1) = _
  have len : w.length-1 = ((a+1)+(m+1)+b)+1 := by simp [w,threeBlock]; omega
  have vanish (t : Nat) (hl : t ≠ 0) (hr : t ≠ a+m+b+2)
      (hm : t < a+1 ∨ a+1+(m+1) ≤ t) : C t = 0 := by
    have hh : t ∉ cutsUsing isUlam w := by
      intro hv
      have := threeBlock_cut_region hv
      omega
    simp [C, hh]
  have leftGap : prefixCount (fun i => C (1+i)) a = 0 := by
    apply prefix_zero; intro i hi; apply vanish <;> omega
  have rightGap : prefixCount (fun i => C (a+1+(m+1)+i)) b = 0 := by
    apply prefix_zero; intro i hi; apply vanish <;> omega
  rw [len, prefixCount, prefix_split C (a+1+(m+1)) b, rightGap,
    prefix_split C (a+1) (m+1)]
  have first : prefixCount C (a+1) = C 0 := by
    rw [Nat.add_comm a 1, prefix_split, leftGap]; simp [prefixCount]
  rw [first, Nat.add_zero, show a+1+(m+1)+b=a+m+b+2 by omega]

#print axioms threeBlock_cut_count
end Abuku
