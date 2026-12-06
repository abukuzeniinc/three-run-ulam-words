import NeighborCounts

namespace Abuku

/-- A horizontal period acts on every row, including the two-block boundary. -/
def RightPeriod (m p : Nat) : Prop :=
  ∀ a b, isUlam (threeBlock a m (b+p)) = isUlam (threeBlock a m b)

private theorem period_mod {f : Nat → Bool} (p q : Nat) (hq : 0<q)
    (periodQ : ∀ b, f (b+q)=f b) (periodP : ∀ b, f (b+p)=f b) :
    ∀ b, f (b+p%q)=f b := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p<q
    · simpa [Nat.mod_eq_of_lt h] using periodP
    · have le : q≤p := by omega
      have subPeriod (b : Nat) : f (b+(p-q))=f b := by
        calc
          f (b+(p-q)) = f (b+(p-q)+q) := (periodQ _).symm
          _ = f (b+p) := by rw [show b+(p-q)+q=b+p by omega]
          _ = f b := periodP b
      rw [Nat.mod_eq_sub_mod le]
      exact ih (p-q) (by omega) subPeriod

/-- The two-block boundary restricts every global right period to a
    multiple of its smallest power-of-two period, for either parity. -/
theorem rightPeriod_dvd (m k p : Nat) (hl : 2^k < m) (hh : m ≤ 2^(k+1))
    (h : RightPeriod m p) : 2^(k+1) ∣ p := by
  let P := 2^(k+1)
  have hP : 0<P := Nat.two_pow_pos _
  have hm : 2≤m := by have := Nat.two_pow_pos k; omega
  have e : m-2+2=m := by omega
  let f := fun b => isUlam (threeBlock 0 m (b+1))
  have periodP (b : Nat) : f (b+P)=f b := by
    dsimp [f, P]
    rw [show b+2^(k+1)+1=b+1+2^(k+1) by omega, ← e]
    exact boundary_power_period (m-2) (k+1) b (by omega)
  have periodp (b : Nat) : f (b+p)=f b := by
    dsimp [f]
    rw [show b+p+1=b+1+p by omega]
    exact h 0 (b+1)
  rw [Nat.dvd_iff_mod_eq_zero]
  change p%P=0
  by_contra hn
  have reduced := period_mod p P hP periodP periodp
  have bound := boundary_period_lower_bound (m-2) k (p%P) (by omega)
    (by rw [pow_succ] at hh; omega) (by omega) (fun b => by
      rw [e, show b+1+p%P=b+p%P+1 by omega]
      exact reduced b)
  have lt := Nat.mod_lt p hP
  have eq : P=2*2^k := by simp [P, pow_succ, Nat.mul_comm]
  omega

/-- For every even middle length, all common periods are precisely the
    multiples of the smallest power of two at least that length. -/
theorem even_rightPeriod_iff (m k p : Nat) (he : m%2=0)
    (hl : 2^k < m) (hh : m ≤ 2^(k+1)) :
    RightPeriod m p ↔ 2^(k+1) ∣ p := by
  let P := 2^(k+1)
  have hm : 2≤m := by have := Nat.two_pow_pos k; omega
  constructor
  · exact rightPeriod_dvd m k p hl hh
  · intro h
    intro a b
    have rem : (b+p)%P=b%P := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero, Nat.mod_mod]
    rw [even_middle_ulam_mod m (k+1) a (b+p) hm he hh,
      even_middle_ulam_mod m (k+1) a b hm he hh, rem]

#print axioms rightPeriod_dvd
#print axioms even_rightPeriod_iff
end Abuku
