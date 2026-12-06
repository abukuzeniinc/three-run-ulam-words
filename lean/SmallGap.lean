import Research

namespace Abuku
open scoped BigOperators

private theorem small_divides : ∀ d : Fin 11, 0 < d.val → d.val ∣ 2520 := by decide

theorem one_hole_rational (a h b : Fin 11) (ha : 2 ≤ a.val) (hh : a < h) (hb : h < b) :
    (∑ d ∈ (Finset.range (b.val+1)).filter (fun d => a.val ≤ d ∧ d ≠ h.val),
      (d : ℚ)⁻¹) ≠ 1 := by
  intro he
  apply one_hole_small a h b ha hh hb
  let D := (Finset.range (b.val+1)).filter (fun d => a.val ≤ d ∧ d ≠ h.val)
  change (∑ d ∈ D, (2520:Nat)/d) = 2520
  have hc : (∑ d ∈ D, (((2520:Nat)/d : Nat) : ℚ)) =
      (∑ d ∈ D, (d:ℚ)⁻¹) * 2520 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hr,had,_⟩ := Finset.mem_filter.mp hd
    have hlt := Finset.mem_range.mp hr
    have hbound := b.isLt
    have hdvd := small_divides ⟨d, by omega⟩ (by change 0 < d; omega)
    have hc : ((((2520:Nat)/d:Nat):ℚ) * (d:ℚ)) = 2520 := by exact_mod_cast Nat.div_mul_cancel hdvd
    have hn : (d:ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    apply (mul_left_inj' hn).mp
    rw [hc]
    rw [mul_right_comm, inv_mul_cancel₀ hn, one_mul]
  change (∑ d ∈ D, (d:ℚ)⁻¹) = 1 at he
  rw [he, one_mul] at hc
  exact_mod_cast hc

#print axioms one_hole_rational
end Abuku
