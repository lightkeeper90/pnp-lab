/-
L06. XOR equations can be added like ordinary equations.

Branch: algebra.
Plain words: a parity rule says "an odd (or even) number of these switches are
on". We prove three facts: two true rules can be added to give a third true
rule, a switch listed twice cancels out, and the rule "nothing at all is odd"
can never hold. So if adding rules together ever produces that impossible
rule, the puzzle has no solution. This is the bookkeeping behind Gaussian
elimination; the file proves each step is correct, not how many steps it takes.

Check it:  lean lean/L06_Parity.lean
-/

namespace PNP

abbrev Assignment := Nat → Bool

/-- XOR of the values of the listed variables (`false` for the empty list). -/
def xorSum (σ : Assignment) : List Nat → Bool
  | [] => false
  | v :: vs => Bool.xor (σ v) (xorSum σ vs)

/-- A parity constraint: a list of variables and the bit their XOR must equal. -/
structure Parity where
  vars : List Nat
  target : Bool

/-- The constraint holds under `σ`. -/
def Parity.Holds (σ : Assignment) (p : Parity) : Prop := xorSum σ p.vars = p.target

/-- The sum of two constraints: join the variable lists, XOR the targets. -/
def Parity.add (p q : Parity) : Parity := ⟨p.vars ++ q.vars, Bool.xor p.target q.target⟩

theorem xorSum_append (σ : Assignment) (a b : List Nat) :
    xorSum σ (a ++ b) = Bool.xor (xorSum σ a) (xorSum σ b) := by
  induction a with
  | nil => cases h : xorSum σ b <;> simp [xorSum, h]
  | cons v vs ih =>
    simp only [List.cons_append, xorSum, ih]
    cases σ v <;> cases xorSum σ vs <;> cases xorSum σ b <;> rfl

/-- **(a) Row operation.** If two constraints hold, so does their sum. -/
theorem add_holds (σ : Assignment) (p q : Parity)
    (hp : p.Holds σ) (hq : q.Holds σ) : (p.add q).Holds σ := by
  unfold Parity.Holds at hp hq ⊢
  simp only [Parity.add, xorSum_append, hp, hq]

/-- **(b) The equation 0 = 1 never holds.** -/
theorem empty_true_never_holds (σ : Assignment) : ¬ Parity.Holds σ ⟨[], true⟩ := by
  intro h
  simp [Parity.Holds, xorSum] at h

/-- **(c) A duplicated variable cancels.** -/
theorem xorSum_cancel (σ : Assignment) (v : Nat) (vs : List Nat) :
    xorSum σ (v :: v :: vs) = xorSum σ vs := by
  simp only [xorSum]
  cases σ v <;> cases xorSum σ vs <;> rfl

/-- The order of the variables does not matter. -/
theorem xorSum_perm (σ : Assignment) {a b : List Nat} (h : a.Perm b) :
    xorSum σ a = xorSum σ b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [xorSum, ih]
  | swap x y l =>
    simp only [xorSum]
    cases σ x <;> cases σ y <;> cases xorSum σ l <;> rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Systems of constraints and derivations by row operations -/

abbrev System := List Parity

/-- Every constraint of the system holds under `σ`. -/
def System.Holds (σ : Assignment) (S : System) : Prop := ∀ p, p ∈ S → p.Holds σ

/-- What can be reached from a system by adding constraints, cancelling a
doubled variable, and reordering variables. -/
inductive Derives (S : System) : Parity → Prop
  | premise {p : Parity} : p ∈ S → Derives S p
  | add {p q : Parity} : Derives S p → Derives S q → Derives S (p.add q)
  | cancel {v : Nat} {vs : List Nat} {t : Bool} :
      Derives S ⟨v :: v :: vs, t⟩ → Derives S ⟨vs, t⟩
  | reorder {vs ws : List Nat} {t : Bool} :
      vs.Perm ws → Derives S ⟨vs, t⟩ → Derives S ⟨ws, t⟩

/-- Every derived constraint holds wherever the whole system holds. -/
theorem derives_sound (σ : Assignment) (S : System) (p : Parity)
    (hd : Derives S p) (hS : S.Holds σ) : p.Holds σ := by
  induction hd with
  | premise hp => exact hS _ hp
  | add _ _ ih₁ ih₂ => exact add_holds σ _ _ ih₁ ih₂
  | cancel _ ih =>
    unfold Parity.Holds at ih ⊢
    rw [← ih]
    exact (xorSum_cancel σ _ _).symm
  | reorder hperm _ ih =>
    unfold Parity.Holds at ih ⊢
    rw [← ih]
    exact (xorSum_perm σ hperm).symm

/-- **Deriving 0 = 1 proves there is no solution.** -/
theorem refutation_sound (S : System) (hd : Derives S ⟨[], true⟩) :
    ¬ ∃ σ : Assignment, S.Holds σ := by
  intro ⟨σ, hσ⟩
  exact empty_true_never_holds σ (derives_sound σ S _ hd hσ)

/-! ### A worked example

`x0 xor x1 = 1`, `x1 xor x2 = 1`, `x0 xor x2 = 1` has no solution: adding the
three equations cancels every variable and leaves 0 = 1. -/

def triangle : System := [⟨[0, 1], true⟩, ⟨[1, 2], true⟩, ⟨[0, 2], true⟩]

theorem triangle_refutation : Derives triangle ⟨[], true⟩ := by
  have h1 : Derives triangle ⟨[0, 1], true⟩ := Derives.premise (by simp [triangle])
  have h2 : Derives triangle ⟨[1, 2], true⟩ := Derives.premise (by simp [triangle])
  have h3 : Derives triangle ⟨[0, 2], true⟩ := Derives.premise (by simp [triangle])
  -- [0,1] + [1,2] = [0,1,1,2] with target 0
  have h12 : Derives triangle ⟨[0, 1, 1, 2], false⟩ := Derives.add h1 h2
  have h12' : Derives triangle ⟨[1, 1, 0, 2], false⟩ :=
    Derives.reorder ((List.Perm.swap 1 0 [1, 2]).trans ((List.Perm.swap 1 0 [2]).cons 1)) h12
  have h02 : Derives triangle ⟨[0, 2], false⟩ := Derives.cancel h12'
  -- [0,2] + [0,2] = [0,2,0,2] with target 1
  have h4 : Derives triangle ⟨[0, 2, 0, 2], true⟩ := Derives.add h02 h3
  have h4' : Derives triangle ⟨[0, 0, 2, 2], true⟩ :=
    Derives.reorder ((List.Perm.swap 0 2 [2]).cons 0) h4
  exact Derives.cancel (Derives.cancel h4')

theorem triangle_unsat : ¬ ∃ σ : Assignment, System.Holds σ triangle :=
  refutation_sound triangle triangle_refutation

end PNP

#print axioms PNP.add_holds
#print axioms PNP.empty_true_never_holds
#print axioms PNP.xorSum_cancel
#print axioms PNP.refutation_sound
#print axioms PNP.triangle_unsat
