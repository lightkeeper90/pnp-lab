/-
L04. A solver's forced moves never lose a solution.

Branch: logic / proof search.
Plain words: when a puzzle contains a rule with only one option left, every
solution must take that option, so a solver may fix it and simplify without
losing any solution. This file proves that, proves the general fact behind it
(fixing some variables and simplifying keeps the puzzle's truth value under
every full assignment that agrees with the fixed values), and proves that a
rule with no options left makes the puzzle unsolvable.

Check it:  lean lean/L04_Propagation.lean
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

theorem Clause.eval_congr_mem {σ τ : Assignment} (c : Clause)
    (h : ∀ l, l ∈ c → σ l.var = τ l.var) : Clause.eval σ c = Clause.eval τ c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have hl : σ l.var = τ l.var := h l (List.mem_cons.2 (Or.inl rfl))
    have hc : Clause.eval σ c = Clause.eval τ c :=
      ih (fun l' hl' => h l' (List.mem_cons.2 (Or.inr hl')))
    simp only [Clause.eval, List.any_cons, Lit.eval] at hc ⊢
    rw [hl, hc]

/-- Two assignments that agree on every variable written in `φ` give `φ` the
same value. -/
theorem CNF.eval_congr_mem {σ τ : Assignment} (φ : CNF)
    (h : ∀ c, c ∈ φ → ∀ l, l ∈ c → σ l.var = τ l.var) : CNF.eval σ φ = CNF.eval τ φ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    have hc : Clause.eval σ c = Clause.eval τ c :=
      Clause.eval_congr_mem c (h c (List.mem_cons.2 (Or.inl rfl)))
    have hφ : CNF.eval σ φ = CNF.eval τ φ :=
      ih (fun c' hc' => h c' (List.mem_cons.2 (Or.inr hc')))
    simp only [CNF.eval, List.all_cons] at hφ ⊢
    rw [hc, hφ]

/-! ### Partial assignments and restriction -/

/-- A partial assignment: each variable is fixed to a value or left open. -/
abbrev Partial := Nat → Option Bool

/-- Literal `l` is already true under the partial assignment `ρ`. -/
def Lit.trueUnder (ρ : Partial) (l : Lit) : Bool := decide (ρ l.var = some l.pos)

/-- Literal `l` is already false under the partial assignment `ρ`. -/
def Lit.falseUnder (ρ : Partial) (l : Lit) : Bool := decide (ρ l.var = some (!l.pos))

/-- Delete from a clause the literals that `ρ` makes false. -/
def Clause.restrict (ρ : Partial) (c : Clause) : Clause :=
  c.filter (fun l => !(Lit.falseUnder ρ l))

/-- Simplify a formula under `ρ`: drop every clause containing a literal made
true, and delete the literals made false from the clauses that remain. -/
def restrict (ρ : Partial) : CNF → CNF
  | [] => []
  | c :: φ =>
    if c.any (Lit.trueUnder ρ) then restrict ρ φ
    else Clause.restrict ρ c :: restrict ρ φ

/-- The total assignment `σ` agrees with `ρ` wherever `ρ` fixes a value. -/
def Agrees (σ : Assignment) (ρ : Partial) : Prop := ∀ v b, ρ v = some b → σ v = b

theorem Clause.eval_of_trueUnder (σ : Assignment) (ρ : Partial) (c : Clause)
    (hσ : Agrees σ ρ) (h : c.any (Lit.trueUnder ρ) = true) : Clause.eval σ c = true := by
  rw [List.any_eq_true] at h
  obtain ⟨l, hl, hm⟩ := h
  unfold Clause.eval
  rw [List.any_eq_true]
  refine ⟨l, hl, ?_⟩
  simp [Lit.trueUnder] at hm
  have := hσ l.var l.pos hm
  simp [Lit.eval, this]

theorem Clause.eval_restrict (σ : Assignment) (ρ : Partial) (c : Clause)
    (hσ : Agrees σ ρ) : Clause.eval σ (Clause.restrict ρ c) = Clause.eval σ c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    unfold Clause.restrict at ih ⊢
    unfold Clause.eval at ih ⊢
    rw [List.filter_cons]
    cases hm : Lit.falseUnder ρ l
    · simp only [Bool.not_false, if_true, List.any_cons, ih]
    · have hl : Lit.eval σ l = false := by
        simp [Lit.falseUnder] at hm
        have := hσ l.var (!l.pos) hm
        simp [Lit.eval, this]
      simp [List.any_cons, hl, ih]

/-- **Restriction lemma.** If the total assignment `σ` agrees with the partial
assignment `ρ`, then the simplified formula has the same truth value under `σ`
as the original. -/
theorem CNF.eval_restrict (σ : Assignment) (ρ : Partial) (φ : CNF)
    (hσ : Agrees σ ρ) : CNF.eval σ (restrict ρ φ) = CNF.eval σ φ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [restrict]
    cases h : c.any (Lit.trueUnder ρ)
    · have hc := Clause.eval_restrict σ ρ c hσ
      simp only [CNF.eval, List.all_cons] at ih ⊢
      simp [hc, ih]
    · have hc := Clause.eval_of_trueUnder σ ρ c hσ h
      simp only [CNF.eval, List.all_cons] at ih ⊢
      simp [hc, ih]

/-- Where the clauses of `restrict ρ φ` come from. -/
theorem mem_restrict {ρ : Partial} {φ : CNF} {c' : Clause} (h : c' ∈ restrict ρ φ) :
    ∃ c, c ∈ φ ∧ c.any (Lit.trueUnder ρ) = false ∧ c' = Clause.restrict ρ c := by
  induction φ with
  | nil => simp [restrict] at h
  | cons c φ ih =>
    simp only [restrict] at h
    cases hc : c.any (Lit.trueUnder ρ)
    · rw [hc] at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨c, List.mem_cons.2 (Or.inl rfl), hc, h⟩
      · obtain ⟨c0, h0, h1, h2⟩ := ih h
        exact ⟨c0, List.mem_cons.2 (Or.inr h0), h1, h2⟩
    · rw [hc] at h
      simp only [if_true] at h
      obtain ⟨c0, h0, h1, h2⟩ := ih h
      exact ⟨c0, List.mem_cons.2 (Or.inr h0), h1, h2⟩

/-- A clause of `φ` with no literal made true survives, in simplified form. -/
theorem restrict_mem {ρ : Partial} {φ : CNF} {c : Clause} (hc : c ∈ φ)
    (hany : c.any (Lit.trueUnder ρ) = false) : Clause.restrict ρ c ∈ restrict ρ φ := by
  induction φ with
  | nil => simp at hc
  | cons c0 φ ih =>
    simp only [restrict]
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [hany]
      simp
    · have := ih hc
      cases h0 : c0.any (Lit.trueUnder ρ)
      · simp [this]
      · simp [this]

/-- Every variable still written in `restrict ρ φ` is one that `ρ` leaves open. -/
theorem open_of_mem_restrict {ρ : Partial} {φ : CNF} {c' : Clause} {l : Lit}
    (hc' : c' ∈ restrict ρ φ) (hl : l ∈ c') : ρ l.var = none := by
  obtain ⟨c, _, hany, rfl⟩ := mem_restrict hc'
  unfold Clause.restrict at hl
  rw [List.mem_filter] at hl
  obtain ⟨hlc, hmf⟩ := hl
  have hmt : Lit.trueUnder ρ l = false := by
    cases hmt : Lit.trueUnder ρ l
    · rfl
    · have : c.any (Lit.trueUnder ρ) = true := List.any_eq_true.2 ⟨l, hlc, hmt⟩
      rw [hany] at this
      exact Bool.noConfusion this
  simp [Lit.falseUnder] at hmf
  simp [Lit.trueUnder] at hmt
  cases hρ : ρ l.var with
  | none => rfl
  | some b =>
    exfalso
    rw [hρ] at hmf hmt
    cases b <;> cases hp : l.pos <;> simp [hp] at hmf hmt

/-- Fill the open variables of `ρ` from `σ`. -/
def extend (ρ : Partial) (σ : Assignment) : Assignment := fun v => (ρ v).getD (σ v)

theorem extend_agrees (ρ : Partial) (σ : Assignment) : Agrees (extend ρ σ) ρ := by
  intro v b h
  simp [extend, h]

/-- A solution of the simplified formula gives a solution of the original:
keep the fixed values and use the solution for the open variables. -/
theorem sat_of_sat_restrict (ρ : Partial) (φ : CNF)
    (h : Satisfiable (restrict ρ φ)) : Satisfiable φ := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨extend ρ σ, ?_⟩
  rw [← CNF.eval_restrict (extend ρ σ) ρ φ (extend_agrees ρ σ)]
  rw [CNF.eval_congr_mem (restrict ρ φ) (σ := extend ρ σ) (τ := σ)]
  · exact hσ
  · intro c hc l hl
    simp [extend, open_of_mem_restrict hc hl]

/-- A solution of the original that agrees with `ρ` also solves the
simplified formula. -/
theorem sat_restrict_of_agrees (ρ : Partial) (φ : CNF) (σ : Assignment)
    (hσ : Agrees σ ρ) (h : CNF.eval σ φ = true) : Satisfiable (restrict ρ φ) :=
  ⟨σ, by rw [CNF.eval_restrict σ ρ φ hσ]; exact h⟩

/-! ### Unit propagation -/

/-- The partial assignment that fixes only the variable of `l`, so that `l`
is true. -/
def unitAssign (l : Lit) : Partial := fun v => if v = l.var then some l.pos else none

/-- **Forced move.** If the one-literal clause `[l]` is in `φ`, every
satisfying assignment makes `l` true. -/
theorem unit_forced (φ : CNF) (l : Lit) (h : [l] ∈ φ) (σ : Assignment)
    (hσ : CNF.eval σ φ = true) : Lit.eval σ l = true := by
  unfold CNF.eval at hσ
  rw [List.all_eq_true] at hσ
  have := hσ [l] h
  simpa [Clause.eval] using this

theorem agrees_unitAssign (σ : Assignment) (l : Lit) (h : Lit.eval σ l = true) :
    Agrees σ (unitAssign l) := by
  intro v b hv
  unfold unitAssign at hv
  simp [Lit.eval] at h
  cases hd : decide (v = l.var)
  · simp at hd
    simp [hd] at hv
  · simp at hd
    simp [hd] at hv
    rw [hd, h, hv]

/-- **Unit propagation is sound.** If `[l]` is a clause of `φ`, then `φ` is
satisfiable exactly when `φ` simplified with `l` set true is satisfiable. -/
theorem unit_propagation (φ : CNF) (l : Lit) (h : [l] ∈ φ) :
    Satisfiable φ ↔ Satisfiable (restrict (unitAssign l) φ) := by
  constructor
  · intro hs
    obtain ⟨σ, hσ⟩ := hs
    exact sat_restrict_of_agrees (unitAssign l) φ σ
      (agrees_unitAssign σ l (unit_forced φ l h σ hσ)) hσ
  · exact sat_of_sat_restrict (unitAssign l) φ

/-- Unit propagation keeps every solution: an assignment satisfying `φ` also
satisfies the simplified formula, unchanged. -/
theorem unit_propagation_keeps (φ : CNF) (l : Lit) (h : [l] ∈ φ) (σ : Assignment)
    (hσ : CNF.eval σ φ = true) : CNF.eval σ (restrict (unitAssign l) φ) = true := by
  rw [CNF.eval_restrict σ (unitAssign l) φ (agrees_unitAssign σ l (unit_forced φ l h σ hσ))]
  exact hσ

/-! ### Conflicts -/

/-- **An empty clause cannot be satisfied.** -/
theorem empty_clause_unsat (φ : CNF) (h : [] ∈ φ) : ¬ Satisfiable φ := by
  intro hs
  obtain ⟨σ, hσ⟩ := hs
  unfold CNF.eval at hσ
  rw [List.all_eq_true] at hσ
  have := hσ [] h
  simp [Clause.eval] at this

/-- If simplifying under `ρ` produces an empty clause, no solution of `φ`
agrees with `ρ`. -/
theorem conflict_no_agreeing (ρ : Partial) (φ : CNF) (h : [] ∈ restrict ρ φ)
    (σ : Assignment) (hσ : Agrees σ ρ) : CNF.eval σ φ = false := by
  cases he : CNF.eval σ φ
  · rfl
  · exfalso
    exact empty_clause_unsat _ h (sat_restrict_of_agrees ρ φ σ hσ he)

/-- **Conflict after a forced move.** If `[l]` is a clause of `φ` and setting
`l` true leaves an empty clause, then `φ` is unsatisfiable. -/
theorem unit_conflict (φ : CNF) (l : Lit) (h : [l] ∈ φ)
    (he : [] ∈ restrict (unitAssign l) φ) : ¬ Satisfiable φ := by
  intro hs
  exact empty_clause_unsat _ he ((unit_propagation φ l h).1 hs)

end PNP

#print axioms PNP.CNF.eval_restrict
#print axioms PNP.unit_forced
#print axioms PNP.unit_propagation
#print axioms PNP.unit_propagation_keeps
#print axioms PNP.sat_of_sat_restrict
#print axioms PNP.empty_clause_unsat
#print axioms PNP.conflict_no_agreeing
#print axioms PNP.unit_conflict
