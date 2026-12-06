import ThreeCount

namespace Abuku
open PowerCuts

def TwoBlockRule : Prop := ∀ (c : Bool) (a b : Nat),
  isUlam (List.replicate (a+1) c ++ List.replicate (b+1) (!c)) = true ↔ a &&& b = 0

theorem middle_value (rule : TwoBlockRule) (a m b i : Nat) (hi : i ≤ m) :
    (if a+1+i ∈ cutsUsing isUlam (threeBlock (a+1) (m+2) (b+1)) then 1 else 0) =
      hit m a b i := by
  have h := threeBlock_middle (a:=a+1) (m:=m+2) (b:=b+1) (i:=i+1) (by omega) (by omega) (by omega)
  rw [show a+1+(i+1)-1=a+1+i by omega, show m+2-(i+1)=(m-i)+1 by omega] at h
  have hl := rule false a i
  have hr := rule true (m-i) b
  simp only [Bool.not_false, Bool.not_true] at hl hr
  rw [hl,hr,Nat.and_comm a i] at h
  simp [hit,hi,h]

theorem edge_count (rule : TwoBlockRule) (n a b : Nat) :
    let M := 2^(n+1)
    isUlam (threeBlock (a+1) M (b+1)) = true ↔ (a+b+1)%M = 0 := by
  let M := 2^(n+1)
  have hM : 2 ≤ M := by dsimp [M]; rw [pow_succ]; have := Nat.two_pow_pos n; omega
  change isUlam (threeBlock (a+1) M (b+1)) = true ↔ (a+b+1)%M = 0
  generalize hs : a+b = s
  induction s using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    let w := threeBlock (a+1) M (b+1)
    let C := fun t => if t ∈ cutsUsing isUlam w then 1 else 0
    have left : 0 ∈ cutsUsing isUlam w ↔ s%M = 0 := by
      rw [threeBlock_first _ _ _ hM]
      cases a with
      | zero =>
        have h := rule true (M-1) b
        simp only [Bool.not_true] at h
        rw [show M-1+1=M by omega, Nat.and_comm] at h
        simpa [threeBlock, ← hs, M] using h
      | succ a =>
        have h := ih (a+b) (by omega) a b rfl
        simpa [show a+b+1=s by omega] using h
    have right : a+M+b ∈ cutsUsing isUlam w ↔ s%M = 0 := by
      rw [show a+M+b = (a+1)+M+b-1 by omega, threeBlock_last _ _ _ hM]
      cases b with
      | zero =>
        have h := rule false a (M-1)
        simp only [Bool.not_false] at h
        rw [show M-1+1=M by omega] at h
        simpa [threeBlock, ← hs, M] using h
      | succ b =>
        have h := ih (a+b) (by omega) a b rfl
        simpa [show a+b+1=s by omega] using h
    have hm : M-2+2 = M := by omega
    have hc := threeBlock_cut_count a (M-2) b
    simp only [hm, show a+(M-2)+b+2=a+M+b by omega] at hc
    change (cutsUsing isUlam w).length = C 0 + prefixCount (fun i => C (a+1+i)) (M-2+1) + C (a+M+b) at hc
    have mid : prefixCount (fun i => C (a+1+i)) (M-2+1) = prefixCount (hit (M-2) a b) M := by
      conv_rhs => arg 2; rw [← hm]
      conv_rhs => rw [prefixCount]
      have hz : hit (M-2) a b (M-2+1) = 0 := by simp [hit]
      rw [hz,Nat.add_zero]
      apply prefix_congr
      intro i hi
      simpa only [C,w,hm] using middle_value rule a (M-2) b i (by omega)
    rw [isUlam_iff_one_cut w (by simp [w,threeBlock]; omega), hc, mid]
    have arithmetic := counted_unique n a b
    change prefixCount (hit (M-2) a b) M + (if (a+b)%M=0 then 2 else 0) = 1 ↔ (a+b+1)%M=0 at arithmetic
    rw [hs] at arithmetic
    dsimp only [C]
    simp only [left,right]
    by_cases h : s%M=0 <;> simp [h] at arithmetic ⊢ <;> omega

#print axioms edge_count
end Abuku
