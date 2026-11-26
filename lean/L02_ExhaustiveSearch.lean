/-
L02. Trying every assignment always works, and the list has 2^n entries.

Branch: algorithms.
Plain words: for a puzzle with n variables, write down every possible list of
n bits and run the checker on each one. This file proves that the list has
exactly 2^n entries with none repeated, that it contains every list of n bits,
and that the puzzle is solvable exactly when one entry passes the checker.
It says nothing about whether that long list can be avoided: that is the open
question.

Check it:  lean lean/L02_ExhaustiveSearch.lean
-/

namespace PNP

/-! ### Shared definitions (copied from L01, files cannot import each other) -/

/-- A literal: a variable index and a sign (`true` = the variable itself). -/
structure Lit where
  var : Nat
  pos : Bool
deriving DecidableEq, Repr

abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assignment := Nat → Bool

def Lit.eval (σ : Assignment) (l : Lit) : Bool := σ l.var == l.pos
def Clause.eval (σ : Assignment) (c : Clause) : Bool := c.any (Lit.eval σ)
def CNF.eval (σ : Assignment) (φ : CNF) : Bool := φ.all (Clause.eval σ)

/-- A formula is satisfiable when some assignment makes every clause true. -/
def Satisfiable (φ : CNF) : Prop := ∃ σ : Assignment, CNF.eval σ φ = true

/-- One more than the largest variable index used in a clause. -/
def Clause.bound : Clause → Nat
  | [] => 0
  | l :: c => max (l.var + 1) (Clause.bound c)

/-- One more than the largest variable index used in a formula. -/
def CNF.bound : CNF → Nat
  | [] => 0
  | c :: φ => max (Clause.bound c) (CNF.bound φ)

/-- A witness is a list of bits; variables past its end read as `false`. -/
def ofBits (w : List Bool) : Assignment := fun v => w.getD v false

/-- The checker: evaluate the formula on the witness. -/
def check (φ : CNF) (w : List Bool) : Bool := CNF.eval (ofBits w) φ

theorem Clause.eval_congr {σ τ : Assignment} (c : Clause)
    (h : ∀ v, v < Clause.bound c → σ v = τ v) : Clause.eval σ c = Clause.eval τ c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have hl : σ l.var = τ l.var := h l.var (by simp [Clause.bound]; omega)
    have hc : Clause.eval σ c = Clause.eval τ c :=
      ih (fun v hv => h v (by simp [Clause.bound]; omega))
    simp only [Clause.eval, List.any_cons, Lit.eval] at hc ⊢
    rw [hl, hc]

theorem CNF.eval_congr {σ τ : Assignment} (φ : CNF)
    (h : ∀ v, v < CNF.bound φ → σ v = τ v) : CNF.eval σ φ = CNF.eval τ φ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    have hc : Clause.eval σ c = Clause.eval τ c :=
      Clause.eval_congr c (fun v hv => h v (by simp [CNF.bound]; omega))
    have hφ : CNF.eval σ φ = CNF.eval τ φ :=
      ih (fun v hv => h v (by simp [CNF.bound]; omega))
    simp only [CNF.eval, List.all_cons] at hφ ⊢
    rw [hc, hφ]

/-- The first `n` values of an assignment, as a list of bits. -/
def toBits (σ : Assignment) (n : Nat) : List Bool := (List.range n).map σ

theorem toBits_length (σ : Assignment) (n : Nat) : (toBits σ n).length = n := by
  simp [toBits]

theorem ofBits_toBits (σ : Assignment) (n v : Nat) (h : v < n) :
    ofBits (toBits σ n) v = σ v := by
  simp [ofBits, toBits, List.getD, h]

theorem check_sound (φ : CNF) (w : List Bool) (h : check φ w = true) : Satisfiable φ :=
  ⟨ofBits w, h⟩

theorem check_complete (φ : CNF) (h : Satisfiable φ) :
    ∃ w : List Bool, w.length = CNF.bound φ ∧ check φ w = true := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨toBits σ (CNF.bound φ), toBits_length _ _, ?_⟩
  unfold check
  rw [CNF.eval_congr φ (fun v hv => ofBits_toBits σ (CNF.bound φ) v hv)]
  exact hσ

/-! ### The list of all candidates -/

/-- Every list of `n` bits: the ones starting with `false`, then the ones
starting with `true`. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).map (fun w => false :: w) ++ (allBits n).map (fun w => true :: w)

/-- **The candidate list has exactly `2 ^ n` entries.** -/
theorem allBits_length (n : Nat) : (allBits n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allBits, List.length_append, List.length_map, ih]
    rw [Nat.pow_succ]
    omega

/-- The candidate list contains exactly the bit lists of length `n`. -/
theorem mem_allBits (n : Nat) (w : List Bool) : w ∈ allBits n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp [allBits]
    | cons b w => simp [allBits]
  | succ n ih =>
    cases w with
    | nil => simp [allBits]
    | cons b w =>
      simp only [allBits, List.mem_append, List.mem_map, List.length_cons]
      constructor
      · intro h
        rcases h with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
        · have hlen := (ih u).1 hu
          cases he
          omega
        · have hlen := (ih u).1 hu
          cases he
          omega
      · intro h
        have hw : w ∈ allBits n := (ih w).2 (by omega)
        cases b
        · exact Or.inl ⟨w, hw, rfl⟩
        · exact Or.inr ⟨w, hw, rfl⟩

/-- No candidate is listed twice, so the `2 ^ n` entries are all different. -/
theorem allBits_nodup (n : Nat) : (allBits n).Nodup := by
  induction n with
  | zero => simp [allBits]
  | succ n ih =>
    unfold List.Nodup at ih ⊢
    simp only [allBits]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact ih.imp (fun hab he => hab (List.cons.inj he).2)
    · rw [List.pairwise_map]
      exact ih.imp (fun hab he => hab (List.cons.inj he).2)
    · intro a ha b hb he
      rw [List.mem_map] at ha hb
      obtain ⟨u, _, rfl⟩ := ha
      obtain ⟨u', _, rfl⟩ := hb
      cases he

/-! ### Brute force decides satisfiability -/

/-- Brute force: run the checker on every bit list of length `CNF.bound φ`. -/
def bruteForce (φ : CNF) : Bool := (allBits (CNF.bound φ)).any (check φ)

/-- The number of candidates brute force looks at. -/
def bruteForceCandidates (φ : CNF) : Nat := (allBits (CNF.bound φ)).length

/-- **Brute force is correct:** it answers `true` exactly on satisfiable formulas. -/
theorem bruteForce_iff (φ : CNF) : bruteForce φ = true ↔ Satisfiable φ := by
  unfold bruteForce
  rw [List.any_eq_true]
  constructor
  · intro h
    obtain ⟨w, _, hw⟩ := h
    exact check_sound φ w hw
  · intro h
    obtain ⟨w, hlen, hw⟩ := check_complete φ h
    exact ⟨w, (mem_allBits _ w).2 hlen, hw⟩

/-- Brute force answers `false` exactly on unsatisfiable formulas. -/
theorem bruteForce_false_iff (φ : CNF) : bruteForce φ = false ↔ ¬ Satisfiable φ := by
  rw [← bruteForce_iff]
  cases bruteForce φ <;> simp

/-- **Brute force looks at `2 ^ n` candidates**, where `n = CNF.bound φ`. -/
theorem bruteForceCandidates_eq (φ : CNF) :
    bruteForceCandidates φ = 2 ^ CNF.bound φ :=
  allBits_length _

/-- Satisfiability is a decidable question: brute force settles every instance. -/
instance (φ : CNF) : Decidable (Satisfiable φ) :=
  decidable_of_iff _ (bruteForce_iff φ)

end PNP

#print axioms PNP.bruteForce_iff
#print axioms PNP.bruteForce_false_iff
#print axioms PNP.allBits_length
#print axioms PNP.mem_allBits
#print axioms PNP.allBits_nodup
#print axioms PNP.bruteForceCandidates_eq
