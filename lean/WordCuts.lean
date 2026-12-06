import Research

namespace Abuku

/-- t encodes the positive cut position t+1. -/
def cutsUsing (test : Word → Bool) (w : Word) : List Nat :=
  (List.range (w.length-1)).filter fun t =>
    let l := w.take (t+1)
    let r := w.drop (t+1)
    l != r && test l && test r

private theorem cuts_congr {f g : Word → Bool} {w : Word}
    (h : ∀ v : Word, v.length < w.length → f v = g v) :
    cutsUsing f w = cutsUsing g w := by
  apply List.filter_congr
  intro t ht
  have ht' := List.mem_range.mp ht
  have hl : (w.take (t+1)).length < w.length := by simp only [List.length_take]; omega
  have hr : (w.drop (t+1)).length < w.length := by simp only [List.length_drop]; omega
  simp only [h _ hl,h _ hr]

theorem wordTest_stable (w : Word) (m n : Nat) (hm : w.length ≤ m) (hn : w.length ≤ n) :
    wordTest m w = wordTest n w := by
  induction m generalizing w n with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    cases n <;> rfl
  | succ m ih =>
    cases n with
    | zero =>
      have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst w; rfl
    | succ n =>
      cases w with
      | nil => rfl
      | cons a w =>
        cases w with
        | nil => rfl
        | cons b r =>
          let w := a::b::r
          change ((cutsUsing (wordTest m) w).length == 1) = ((cutsUsing (wordTest n) w).length == 1)
          have hw : w.length ≤ m+1 := hm
          have hw' : w.length ≤ n+1 := hn
          rw [cuts_congr (g := wordTest n) (fun v hv => ih v n (by omega) (by omega))]

theorem isUlam_iff_one_cut (w : Word) (hw : 2 ≤ w.length) :
    isUlam w = true ↔ (cutsUsing isUlam w).length = 1 := by
  match w with
  | a::b::r =>
    let w := a::b::r
    change (((cutsUsing (wordTest (r.length+1)) w).length == 1) = true) ↔ _
    have hh : w.length = r.length+2 := rfl
    rw [cuts_congr (g := isUlam) (fun v hv => wordTest_stable v _ _ (by omega) (by rfl))]
    simp [w]
  | [] | [_] => simp at hw

#print axioms wordTest_stable
#print axioms isUlam_iff_one_cut

theorem isUlam_run (c : Bool) (n : Nat) :
    isUlam (List.replicate n c) = true ↔ n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => change false = true ↔ 0 = 1; decide
    | succ n =>
      cases n with
      | zero => exact iff_of_true rfl rfl
      | succ n =>
        let w := List.replicate (n+2) c
        have hw : w.length = n+2 := List.length_replicate
        have hempty : cutsUsing isUlam w = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro t ht hvalid
          have hbound := List.mem_range.mp ht
          rw [hw] at hbound
          simp only [w, List.take_replicate, List.drop_replicate,
            Bool.and_eq_true, bne_iff_ne] at hvalid
          obtain ⟨⟨hne, hl⟩,hr⟩ := hvalid
          have hl' := (ih _ (by omega)).mp hl
          have hr' := (ih _ (by omega)).mp hr
          exact hne (by rw [hl', hr'])
        rw [isUlam_iff_one_cut w (by omega), hempty]
        simp
#print axioms isUlam_run
end Abuku
