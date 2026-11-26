/-
L05. The resolution rule is sound.

Branch: proof theory.
Plain words: resolution is one simple rule: from "x or A" and "not x or B"
conclude "A or B". We prove the rule never lies: every assignment that makes
both starting clauses true makes the conclusion true. So if a chain of such
steps ends in the empty clause, the puzzle has no solution at all. This is the
kind of step-by-step record a SAT solver can write down when it answers
"no solution". Nothing here says how long such a chain has to be.

Check it:  lean lean/L05_Resolution.lean
-/

namespace PNP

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

/-- Remove every copy of one literal from a clause. -/
def Clause.remove (l : Lit) (c : Clause) : Clause := c.filter (fun m => m != l)

/-- The resolvent on variable `v`: `c₁` without the positive literal on `v`,
followed by `c₂` without the negative literal on `v`. -/
def resolvent (v : Nat) (c₁ c₂ : Clause) : Clause :=
  Clause.remove ⟨v, true⟩ c₁ ++ Clause.remove ⟨v, false⟩ c₂

/-- A clause is true exactly when one of its literals is true. -/
theorem Clause.eval_true_iff (σ : Assignment) (c : Clause) :
    Clause.eval σ c = true ↔ ∃ l, l ∈ c ∧ Lit.eval σ l = true := by
  simp [Clause.eval, List.any_eq_true]

/-- Removing a literal that is false keeps a true clause true. -/
theorem Clause.eval_remove (σ : Assignment) (l : Lit) (c : Clause)
    (hc : Clause.eval σ c = true) (hl : Lit.eval σ l = false) :
    Clause.eval σ (Clause.remove l c) = true := by
  rw [Clause.eval_true_iff] at hc ⊢
  obtain ⟨m, hm, hmt⟩ := hc
  refine ⟨m, ?_, hmt⟩
  have hne : m ≠ l := by
    intro h
    rw [h, hl] at hmt
    cases hmt
  unfold Clause.remove
  rw [List.mem_filter]
  exact ⟨hm, by simp [hne]⟩

theorem Clause.eval_append (σ : Assignment) (a b : Clause) :
    Clause.eval σ (a ++ b) = (Clause.eval σ a || Clause.eval σ b) := by
  simp [Clause.eval, List.any_append]

/-- **The resolution rule is sound.** Any assignment that satisfies both
clauses satisfies their resolvent on `v`. (The rule is normally used when `c₁`
contains the positive literal on `v` and `c₂` the negative one; the statement
is true even without that.) -/
theorem resolvent_sound (σ : Assignment) (v : Nat) (c₁ c₂ : Clause)
    (h₁ : Clause.eval σ c₁ = true) (h₂ : Clause.eval σ c₂ = true) :
    Clause.eval σ (resolvent v c₁ c₂) = true := by
  unfold resolvent
  rw [Clause.eval_append]
  cases hv : σ v with
  | true =>
    have hl : Lit.eval σ ⟨v, false⟩ = false := by simp [Lit.eval, hv]
    rw [Clause.eval_remove σ _ c₂ h₂ hl]
    simp
  | false =>
    have hl : Lit.eval σ ⟨v, true⟩ = false := by simp [Lit.eval, hv]
    rw [Clause.eval_remove σ _ c₁ h₁ hl]
    simp

/-- Resolution derivations from a formula `φ`: a clause is derived when it is
one of the clauses of `φ`, or it is the resolvent of two derived clauses, the
first containing `v` and the second containing `not v`. -/
inductive Derives (φ : CNF) : Clause → Prop
  | premise {c : Clause} : c ∈ φ → Derives φ c
  | resolve {c₁ c₂ : Clause} (v : Nat) :
      Derives φ c₁ → Derives φ c₂ →
      (⟨v, true⟩ : Lit) ∈ c₁ → (⟨v, false⟩ : Lit) ∈ c₂ →
      Derives φ (resolvent v c₁ c₂)

/-- **Derivations are sound:** every derived clause is true under every
assignment that satisfies the formula. -/
theorem derives_sound (σ : Assignment) (φ : CNF) (c : Clause)
    (hd : Derives φ c) (hφ : CNF.eval σ φ = true) : Clause.eval σ c = true := by
  induction hd with
  | premise hc =>
    simp only [CNF.eval, List.all_eq_true] at hφ
    exact hφ _ hc
  | resolve v _ _ _ _ ih₁ ih₂ => exact resolvent_sound σ v _ _ ih₁ ih₂

/-- **A refutation proves unsatisfiability:** if the empty clause can be
derived from `φ`, then `φ` has no satisfying assignment. -/
theorem refutation_sound (φ : CNF) (hd : Derives φ []) : ¬ Satisfiable φ := by
  intro ⟨σ, hσ⟩
  have h := derives_sound σ φ [] hd hσ
  simp [Clause.eval] at h

/-! ### A worked example

`(x0 or x1)`, `(not x0 or x1)`, `(not x1)` has no solution, shown by two
resolution steps. -/

def exampleCNF : CNF :=
  [[⟨0, true⟩, ⟨1, true⟩], [⟨0, false⟩, ⟨1, true⟩], [⟨1, false⟩]]

theorem example_refutation : Derives exampleCNF [] :=
  Derives.resolve 1
    (Derives.resolve 0
      (Derives.premise (c := [⟨0, true⟩, ⟨1, true⟩]) (by decide))
      (Derives.premise (c := [⟨0, false⟩, ⟨1, true⟩]) (by decide))
      (by decide) (by decide))
    (Derives.premise (c := [⟨1, false⟩]) (by decide))
    (by decide) (by decide)

theorem example_unsat : ¬ Satisfiable exampleCNF :=
  refutation_sound exampleCNF example_refutation

end PNP

#print axioms PNP.resolvent_sound
#print axioms PNP.derives_sound
#print axioms PNP.refutation_sound
#print axioms PNP.example_unsat
