import WordCuts

namespace Abuku

def threeBlock (a m b : Nat) : Word :=
  List.replicate a false ++ (List.replicate m true ++ List.replicate b false)

/-- p is the number of symbols on the left of the cut. -/
theorem threeBlock_cut_region {a m b t : Nat}
    (h : t ∈ cutsUsing isUlam (threeBlock a m b)) :
    t+1 = 1 ∨ t+1 = a+m+b-1 ∨ (a < t+1 ∧ t+1 < a+m) := by
  obtain ⟨ht, hv⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true, bne_iff_ne] at hv
  by_cases hl : t+1 ≤ a
  · left
    have he : (threeBlock a m b).take (t+1) = List.replicate (t+1) false := by
      simp [threeBlock, List.take_append_eq_append_take, List.take_replicate, Nat.sub_eq_zero_of_le hl, Nat.min_eq_left hl]
    rw [he] at hv
    exact (isUlam_run _ _).mp hv.1.2
  · by_cases hr : a+m ≤ t+1
    · right; left
      have he : (threeBlock a m b).drop (t+1) = List.replicate (b-(t+1-a-m)) false := by
        simp [threeBlock, List.drop_append_eq_append_drop, List.drop_replicate, Nat.sub_eq_zero_of_le (show a ≤ t+1 by omega),
          Nat.sub_eq_zero_of_le (show m ≤ t+1-a by omega)]
      rw [he] at hv
      have := (isUlam_run _ _).mp hv.2
      omega
    · omega

#print axioms threeBlock_cut_region
/-- Internal cuts correspond directly to two shorter, two-block words. -/
theorem threeBlock_middle {a m b i : Nat} (ha : 0 < a) (hi : 0 < i) (hm : i < m) :
    a+i-1 ∈ cutsUsing isUlam (threeBlock a m b) ↔
      isUlam (List.replicate a false ++ List.replicate i true) = true ∧
      isUlam (List.replicate (m-i) true ++ List.replicate b false) = true := by
  have hp : a+i-1+1 = a+i := by omega
  have hl : (threeBlock a m b).take (a+i) =
      List.replicate a false ++ List.replicate i true := by
    simp [threeBlock, List.take_append_eq_append_take, List.take_replicate,
      Nat.min_eq_right (show a ≤ a+i by omega), Nat.min_eq_left (show i ≤ m by omega),
      Nat.sub_eq_zero_of_le (show i ≤ m by omega)]
  have hr : (threeBlock a m b).drop (a+i) =
      List.replicate (m-i) true ++ List.replicate b false := by
    simp [threeBlock, List.drop_append_eq_append_drop, List.drop_replicate,
      Nat.sub_eq_zero_of_le (show a ≤ a+i by omega), Nat.sub_eq_zero_of_le (show i ≤ m by omega)]
  have hn : List.replicate a false ++ List.replicate i true ≠
      List.replicate (m-i) true ++ List.replicate b false := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m-i ≠ 0)
    simp [hj, List.replicate_succ]
  have hbnd : a+i-1 < (threeBlock a m b).length-1 := by simp [threeBlock]; omega
  simp only [cutsUsing, List.mem_filter, List.mem_range, hbnd, true_and,
    hp, hl, hr, Bool.and_eq_true, bne_iff_ne, hn]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hn,h.1⟩,h.2⟩⟩

#print axioms threeBlock_middle
theorem threeBlock_first (a m b : Nat) (hm : 2 ≤ m) :
    0 ∈ cutsUsing isUlam (threeBlock (a+1) m b) ↔ isUlam (threeBlock a m b) = true := by
  have hlen : (threeBlock a m b).length = a+m+b := by simp [threeBlock]; omega
  have hn : [false] ≠ threeBlock a m b := by
    intro e
    have he := congrArg List.length e
    simp [hlen] at he
    omega
  have he : threeBlock (a+1) m b = false :: threeBlock a m b := by
    simp [threeBlock, List.replicate_succ]
  simp [cutsUsing, he, hn, hlen, show 0 < a+m+b by omega, show isUlam [false] = true by rfl]

theorem threeBlock_last (a m b : Nat) (hm : 2 ≤ m) :
    a+m+b-1 ∈ cutsUsing isUlam (threeBlock a m (b+1)) ↔ isUlam (threeBlock a m b) = true := by
  let u := threeBlock a m b
  have hu : u.length = a+m+b := by simp [u, threeBlock]; omega
  have he : threeBlock a m (b+1) = u ++ [false] := by
    simp [u, threeBlock, List.replicate_succ', List.append_assoc]
  have hp : a+m+b-1+1 = u.length := by omega
  have hn : u ≠ [false] := by
    intro e
    have he' := congrArg List.length e
    simp [hu] at he'
    omega
  have hb : a+m+b-1 < u.length := by omega
  simp [cutsUsing, he, hp, hn, hb, show isUlam [false] = true by rfl, u]

#print axioms threeBlock_first
#print axioms threeBlock_last
end Abuku
