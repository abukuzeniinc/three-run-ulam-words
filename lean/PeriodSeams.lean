import BoundaryPeriod

namespace Abuku

/-- A power-of-two candidate is a period on the entire grid exactly when the
    two opposite edges of the first closed square agree. -/
theorem period_iff_seams (t k : Nat) (ht : t+1 < 2^k) :
    (∀ a b, threeRunTest t a b = residueTable t k a b) ↔
      (∀ b ≤ 2^k, threeRunTest t (2^k) b = threeRunTest t 0 b) ∧
      (∀ a ≤ 2^k, threeRunTest t a (2^k) = threeRunTest t a 0) := by
  let P := 2^k
  constructor
  · intro h
    constructor
    · intro b _
      rw [h P b, h 0 b]
      simp [residueTable, P]
    · intro a _
      rw [h a P, h a 0]
      simp [residueTable, P]
  · rintro ⟨row,col⟩
    have onSquare (a b : Nat) (ha : a ≤ P) (hb : b ≤ P) :
        threeRunTest t a b = residueTable t k a b := by
      change _ = threeRunTest t (a%P) (b%P)
      by_cases ea : a = P
      · subst a
        rw [Nat.mod_self, row b hb]
        by_cases eb : b=P
        · subst b
          rw [Nat.mod_self, col 0 (by omega)]
        · rw [Nat.mod_eq_of_lt (show b<P by omega)]
      · rw [Nat.mod_eq_of_lt (show a<P by omega)]
        by_cases eb : b=P
        · subst b
          rw [Nat.mod_self, col a ha]
        · rw [Nat.mod_eq_of_lt (show b<P by omega)]
    apply period_from_finite_checks t k ht
    · intro j
      rw [← onSquare 0 (j.val+1) (by omega) (by have := j.isLt; omega), threeRunTest]
    · intro i
      rw [← onSquare (i.val+1) 0 (by have := i.isLt; omega) (by omega), threeRunTest]
    · intro i j
      have hi : i.val < P := i.isLt
      have hj : j.val < P := j.isLt
      rw [← onSquare i.val (j.val+1) (by omega) (by omega),
        ← onSquare (i.val+1) j.val (by omega) (by omega),
        ← onSquare (i.val+1) (j.val+1) (by omega) (by omega), threeRunTest]

#print axioms period_iff_seams
open PowerCuts

private theorem hit_last_row (t k b : Nat) (ht : t < 2^k) :
    prefixCount (hit t (2^k-1) b) (t+1) =
      (if t &&& b = 0 then 1 else 0) := by
  rw [show t+1=1+t by omega, prefix_split]
  have h : prefixCount (fun i => hit t (2^k-1) b (1+i)) t = 0 := by
    apply prefix_zero
    intro i hi
    have hx : (1+i) &&& (2^k-1) = 1+i := Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
    simp [hit, hx]
  rw [h]
  simp [prefixCount, hit]

private theorem even_mask_succ_zero {t b : Nat} (he : t%2=0) :
    ((t+1) &&& b = 0) ↔ (t &&& b = 0) ∧ b%2 = 0 := by
  have h₁ := Nat.and_div_two (a:=t+1) (b:=b)
  have h₂ := Nat.and_div_two (a:=t) (b:=b)
  have r₁ := Nat.and_mod_two_eq_one (a:=t+1) (b:=b)
  have r₂ := Nat.and_mod_two_eq_one (a:=t) (b:=b)
  rw [show (t+1)/2=t/2 by omega] at h₁
  omega

private theorem even_mask_pair (t q : Nat) (ht : t%2=0) : t &&& (2*q+1) = t &&& (2*q) := by
  have h₁ := Nat.and_div_two (a:=t) (b:=2*q+1)
  have h₂ := Nat.and_div_two (a:=t) (b:=2*q)
  have r₁ := Nat.and_mod_two_eq_one (a:=t) (b:=2*q+1)
  have r₂ := Nat.and_mod_two_eq_one (a:=t) (b:=2*q)
  rw [show (2*q+1)/2=q by omega] at h₁
  rw [show (2*q)/2=q by omega] at h₂
  omega

/-- For an even middle length the penultimate row suffices to settle the
    seam, provided its even columns agree with the shifted boundary bits. -/
theorem even_row_seam_of_previous (t k : Nat) (ht : t+1 < 2^k) (he : t%2=0)
    (previous : ∀ b, threeRunTest t (2^k-1) (b+1) =
      (b%2 == 1 && (t &&& b == 0))) :
    ∀ b, threeRunTest t (2^k) b = threeRunTest t 0 b := by
  have hp : 2^k-1+1=2^k := by have := Nat.two_pow_pos k; omega
  intro b
  induction b with
  | zero =>
    have hx : (2^k-1) &&& (t+1) = t+1 := by
      rw [Nat.and_comm]
      exact Nat.and_two_pow_sub_one_of_lt_two_pow ht
    conv_lhs => rw [← hp]
    simp [threeRunTest, hx]
  | succ b ih =>
    conv_lhs => rw [← hp, threeRunTest]
    rw [hp, ih, previous, hit_last_row t k b (by omega), threeRunTest]
    cases b with
    | zero => simp [threeRunTest]
    | succ b =>
      rw [threeRunTest]
      simp only [beq_iff_eq, Bool.and_eq_true, even_mask_succ_zero he]
      by_cases hb : b%2=0
      · have hb' : (b+1)%2=1 := by omega
        have hb'' : (b+1)%2≠0 := by omega
        have hx : t &&& (b+1) = t &&& b := by
          have hh : b=2*(b/2) := by omega
          conv_lhs => arg 2; rw [hh]
          conv_rhs => arg 2; rw [hh]
          exact even_mask_pair t (b/2) he
        by_cases h : t &&& b=0 <;> simp [hb,hb',hb'',hx,h,even_mask_succ_zero he]
      · have hb' : (b+1)%2=0 := by omega
        have hb'' : (b+1)%2≠1 := by omega
        by_cases h : t &&& (b+1)=0 <;> simp [hb,hb',hb'',h,even_mask_succ_zero he]

#print axioms even_row_seam_of_previous
end Abuku
