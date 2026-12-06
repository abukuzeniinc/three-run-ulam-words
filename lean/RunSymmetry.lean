import PeriodSeams

namespace Abuku
open PowerCuts

private theorem reverse_prefix (f : Nat → Nat) (n : Nat) :
    prefixCount (fun x => f (n-x)) (n+1) = prefixCount f (n+1) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+1=1+(n+1) by omega, prefix_split]
    have h : prefixCount (fun i => f (n+1-(1+i))) (n+1) =
        prefixCount (fun i => f (n-i)) (n+1) := by
      apply prefix_congr
      intro i hi
      congr 1
      omega
    rw [h, ih]
    simp [prefixCount, Nat.add_comm]

theorem middle_count_symm (t a b : Nat) :
    prefixCount (hit t a b) (t+1) = prefixCount (hit t b a) (t+1) := by
  rw [← reverse_prefix (hit t b a) t]
  apply prefix_congr
  intro x hx
  simp only [hit, show x ≤ t by omega, show t-x ≤ t by omega, true_and,
    show t-(t-x)=x by omega, and_comm]

/-- Reversing the outer lengths preserves the three-run membership test. -/
theorem threeRunTest_symm (t a b : Nat) : threeRunTest t a b = threeRunTest t b a := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => rw [threeRunTest, threeRunTest, Nat.and_comm]
  | succ a =>
    cases b with
    | zero => rw [threeRunTest, threeRunTest, Nat.and_comm]
    | succ b =>
      rw [threeRunTest, threeRunTest, middle_count_symm t a b,
        threeRunTest_symm t a (b+1), threeRunTest_symm t (a+1) b]
      congr 1
      omega
termination_by a+b

theorem period_iff_one_seam (t k : Nat) (ht : t+1 < 2^k) :
    (∀ a b, threeRunTest t a b = residueTable t k a b) ↔
      ∀ b ≤ 2^k, threeRunTest t (2^k) b = threeRunTest t 0 b := by
  rw [period_iff_seams t k ht]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  intro a ha
  rw [threeRunTest_symm t a (2^k), threeRunTest_symm t a 0]
  exact h a ha

theorem even_period_of_previous (t k : Nat) (ht : t+1 < 2^k) (he : t%2=0)
    (previous : ∀ b, threeRunTest t (2^k-1) (b+1) =
      (b%2 == 1 && (t &&& b == 0))) :
    ∀ a b, threeRunTest t a b = residueTable t k a b :=
  (period_iff_one_seam t k ht).mpr fun b _ => even_row_seam_of_previous t k ht he previous b

#print axioms threeRunTest_symm
#print axioms period_iff_one_seam
#print axioms even_period_of_previous
end Abuku
