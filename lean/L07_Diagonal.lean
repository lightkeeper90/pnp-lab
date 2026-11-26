/-
L07. The diagonal argument and the pigeonhole principle.

Branch: logic.
Plain words: (a) take any numbered list of yes/no questions about numbers;
flipping the n-th answer of the n-th question builds a question that is not on
the list. So no list holds them all. (b) If n+1 pigeons go into n holes, two
pigeons share a hole. We check the case of 4 pigeons and 3 holes by trying
every placement, then prove it for every n by induction.

Check it:  lean lean/L07_Diagonal.lean
-/

namespace PNP

/-! ### (a) Cantor's diagonal argument -/

/-- **Diagonal argument.** For every list `f 0, f 1, f 2, ...` of yes/no
functions on the numbers there is a yes/no function that differs from every
entry of the list. -/
theorem cantor_diagonal (f : Nat → (Nat → Bool)) :
    ∃ g : Nat → Bool, ∀ n, g ≠ f n := by
  refine ⟨fun n => !(f n n), ?_⟩
  intro n h
  have hn := congrFun h n
  cases hb : f n n <;> simp [hb] at hn

/-- The same argument for any index type: no `f : α → (α → Bool)` reaches
every function `α → Bool`. -/
theorem cantor_general {α : Type} (f : α → (α → Bool)) :
    ∃ g : α → Bool, ∀ a, g ≠ f a := by
  refine ⟨fun a => !(f a a), ?_⟩
  intro a h
  have ha := congrFun h a
  cases hb : f a a <;> simp [hb] at ha

/-! ### (b) Pigeonhole, small case by exhaustive check -/

/-- Any four values taken from three possibilities contain two equal ones.
Checked by trying all 81 combinations. -/
theorem four_values_in_three_collide :
    ∀ a b c d : Fin 3, a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  decide

/-- **Pigeonhole, 4 into 3.** There is no one-to-one map from `Fin 4` to `Fin 3`. -/
theorem pigeonhole_4_3 : ¬ ∃ f : Fin 4 → Fin 3, ∀ i j, f i = f j → i = j := by
  intro ⟨f, hf⟩
  rcases four_values_in_three_collide (f 0) (f 1) (f 2) (f 3) with h | h | h | h | h | h <;>
    exact absurd (hf _ _ h) (by decide)

/-! ### (b) Pigeonhole, every size, by induction -/

/-- Pigeonhole on plain numbers: if `f` sends each of `0, ..., n` to a value
below `n`, two different inputs get the same value. -/
theorem pigeonhole_nat : ∀ (n : Nat) (f : Nat → Nat),
    (∀ i, i < n + 1 → f i < n) → ∃ i j, i < j ∧ j < n + 1 ∧ f i = f j := by
  intro n
  induction n with
  | zero =>
    intro f hf
    exact absurd (hf 0 (by omega)) (by omega)
  | succ n ih =>
    intro f hf
    by_cases h : ∃ i, i < n + 1 ∧ f i = f (n + 1)
    · obtain ⟨i, hi, he⟩ := h
      exact ⟨i, n + 1, hi, by omega, he⟩
    · have hne : ∀ i, i < n + 1 → f i ≠ f (n + 1) := fun i hi he => h ⟨i, hi, he⟩
      -- close the gap left by the value f (n+1)
      have hg : ∀ i, i < n + 1 →
          (if f (n + 1) < f i then f i - 1 else f i) < n := by
        intro i hi
        have h1 := hf i (by omega)
        have h2 := hf (n + 1) (by omega)
        have h3 := hne i hi
        split <;> omega
      obtain ⟨i, j, hij, hj, he⟩ :=
        ih (fun i => if f (n + 1) < f i then f i - 1 else f i) hg
      refine ⟨i, j, hij, by omega, ?_⟩
      have h3 := hne i (by omega)
      have h4 := hne j hj
      split at he <;> split at he <;> omega

/-- **Pigeonhole, every size.** There is no one-to-one map from `Fin (n+1)`
to `Fin n`. -/
theorem pigeonhole (n : Nat) :
    ¬ ∃ f : Fin (n + 1) → Fin n, ∀ i j, f i = f j → i = j := by
  intro ⟨f, hf⟩
  have hF : ∀ i, i < n + 1 →
      (if h : i < n + 1 then (f ⟨i, h⟩).val else 0) < n := by
    intro i hi
    rw [dif_pos hi]
    exact (f ⟨i, hi⟩).isLt
  obtain ⟨i, j, hij, hj, he⟩ :=
    pigeonhole_nat n (fun i => if h : i < n + 1 then (f ⟨i, h⟩).val else 0) hF
  have hi : i < n + 1 := by omega
  simp only [dif_pos hi, dif_pos hj] at he
  have hEq := hf ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext he)
  have hval : i = j := Fin.mk.inj hEq
  omega

end PNP

#print axioms PNP.cantor_diagonal
#print axioms PNP.cantor_general
#print axioms PNP.pigeonhole_4_3
#print axioms PNP.pigeonhole
