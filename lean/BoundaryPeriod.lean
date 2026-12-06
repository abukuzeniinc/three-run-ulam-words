import ArbitraryMiddle

namespace Abuku

/-- At either boundary the three-run test specializes to the two-run rule. -/
theorem boundary_test (t b : Nat) :
    isUlam (threeBlock 0 (t+2) (b+1)) = ((t+1) &&& b == 0) := by
  rw [← threeRunTest_correct, threeRunTest]

private theorem upper_half_bit {k x : Nat} (hl : 2^k ≤ x) (hh : x < 2*2^k) :
    x.testBit k = true := by
  have hx : x / 2^k = 1 := by
    have hp := Nat.two_pow_pos k
    apply Nat.div_eq_of_lt_le <;> omega
  simp [Nat.testBit_to_div_mod, hx]

/-- No positive period below the next power of two can work on the boundary.
    Therefore it cannot be a period valid for every outer length. -/
theorem boundary_period_lower_bound (t k p : Nat)
    (hl : 2^k ≤ t+1) (hh : t+1 < 2*2^k) (hp : 0<p)
    (period : ∀ b : Nat, isUlam (threeBlock 0 (t+2) (b+1+p)) =
      isUlam (threeBlock 0 (t+2) (b+1))) :
    2*2^k ≤ p := by
  let H := 2^k
  have hH : 0 < H := Nat.two_pow_pos k
  by_contra hn
  have reach : ∃ n : Nat, H ≤ n*p ∧ n*p < 2*H := by
    by_cases hpH : H ≤ p
    · exact ⟨1, by omega, by omega⟩
    · let q := (H-1)/p
      have he : p*q + (H-1)%p = H-1 := Nat.div_add_mod _ _
      have hr := Nat.mod_lt (H-1) hp
      refine ⟨q+1, ?_, ?_⟩ <;> rw [Nat.add_mul, Nat.mul_comm q p, Nat.one_mul] <;> omega
  obtain ⟨n,hnL,hnR⟩ := reach
  have accepted (j : Nat) : isUlam (threeBlock 0 (t+2) (j*p+1)) = true := by
    induction j with
    | zero => simp [boundary_test]
    | succ j ih =>
      rw [show (j+1)*p+1=j*p+1+p by rw [Nat.add_mul]; omega, period, ih]
  have hu := accepted n
  rw [boundary_test, beq_iff_eq] at hu
  have hb := congrArg (fun x : Nat => x.testBit k) hu
  simp [upper_half_bit hl hh, upper_half_bit hnL hnR] at hb

#print axioms boundary_period_lower_bound

private theorem mask_mod {x k : Nat} (h : x < 2^k) (y : Nat) :
    x &&& y = x &&& (y % 2^k) := by
  have left : x &&& y < 2^k := lt_of_le_of_lt Nat.and_le_left h
  have hm : (x &&& y) % 2^k = (x%2^k &&& y%2^k) := Nat.and_mod_two_pow
  simpa only [Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt h] using hm

theorem boundary_power_period (t k b : Nat) (h : t+1 < 2^k) :
    isUlam (threeBlock 0 (t+2) (b+1+2^k)) = isUlam (threeBlock 0 (t+2) (b+1)) := by
  rw [show b+1+2^k=(b+2^k)+1 by omega, boundary_test, boundary_test]
  rw [mask_mod h (b+2^k), mask_mod h b, Nat.add_mod_right]

#print axioms boundary_power_period
open PowerCuts

def residueTable (t k a b : Nat) : Bool :=
  threeRunTest t (a % 2^k) (b % 2^k)

/-- A candidate period can be verified via two finite boundary checks and one
    finite check of the interior recurrence, including wraparound. -/
theorem period_from_finite_checks (t k : Nat) (ht : t+1 < 2^k)
    (left : ∀ j : Fin (2^k),
      residueTable t k 0 (j.val+1) = ((t+1) &&& j.val == 0))
    (right : ∀ i : Fin (2^k),
      residueTable t k (i.val+1) 0 = (i.val &&& (t+1) == 0))
    (inside : ∀ i j : Fin (2^k),
      residueTable t k (i.val+1) (j.val+1) =
        (((if residueTable t k i.val (j.val+1) then 1 else 0) +
          prefixCount (hit t i.val j.val) (t+1) +
          (if residueTable t k (i.val+1) j.val then 1 else 0)) == 1))
    (a b : Nat) : threeRunTest t a b = residueTable t k a b := by
  let P := 2^k
  have hP : 0 < P := Nat.two_pow_pos k
  have step (n : Nat) : (n%2^k+1)%2^k = (n+1)%2^k := Nat.mod_add_mod _ _ _
  cases a with
  | zero =>
    cases b with
    | zero => simp [threeRunTest, residueTable]
    | succ b =>
      have h := left ⟨b%P, Nat.mod_lt _ hP⟩
      rw [threeRunTest, mask_mod ht b]
      simpa only [residueTable, step, P] using h.symm
  | succ a =>
    cases b with
    | zero =>
      have h := right ⟨a%P, Nat.mod_lt _ hP⟩
      rw [threeRunTest, Nat.and_comm a, mask_mod ht a, Nat.and_comm (t+1)]
      simpa only [residueTable, step, P] using h.symm
    | succ b =>
      rw [threeRunTest,
        period_from_finite_checks t k ht left right inside a (b+1),
        period_from_finite_checks t k ht left right inside (a+1) b]
      have hc : prefixCount (hit t a b) (t+1) =
          prefixCount (hit t (a%P) (b%P)) (t+1) := by
        apply prefix_congr
        intro i hi
        unfold hit
        rw [mask_mod (show i < 2^k by omega) a, mask_mod (show t-i < 2^k by omega) b]
      rw [hc]
      have h := inside ⟨a%P, Nat.mod_lt _ hP⟩ ⟨b%P, Nat.mod_lt _ hP⟩
      simpa only [residueTable, P, step, Nat.mod_mod] using h.symm
termination_by a+b

#print axioms period_from_finite_checks
/-- The finite conditions are also necessary for the reduced table. -/
theorem finite_checks_of_period (t k : Nat)
    (h : ∀ a b, threeRunTest t a b = residueTable t k a b) :
    (∀ j : Fin (2^k),
      residueTable t k 0 (j.val+1) = ((t+1) &&& j.val == 0)) ∧
    (∀ i : Fin (2^k),
      residueTable t k (i.val+1) 0 = (i.val &&& (t+1) == 0)) ∧
    (∀ i j : Fin (2^k),
      residueTable t k (i.val+1) (j.val+1) =
        (((if residueTable t k i.val (j.val+1) then 1 else 0) +
          prefixCount (hit t i.val j.val) (t+1) +
          (if residueTable t k (i.val+1) j.val then 1 else 0)) == 1)) := by
  refine ⟨fun j => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [← h, threeRunTest]
  · rw [← h, threeRunTest]
  · rw [← h i.val (j.val+1), ← h (i.val+1) j.val, ← h (i.val+1) (j.val+1), threeRunTest]

#print axioms finite_checks_of_period
end Abuku
