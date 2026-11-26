/-
L01. Checking a proposed answer is cheap.

Branch: foundations (used by every other file).
Plain words: a puzzle (a CNF formula) is satisfiable exactly when some short
list of bits passes the checker, and the checker looks at each literal of the
puzzle at most once. This is the "NP" half of the question, made precise.

Check it:  lean lean/L01_Checking.lean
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

/-- One more than the largest variable index used in a clause. -/
def Clause.bound : Clause → Nat
  | [] => 0
  | l :: c => max (l.var + 1) (Clause.bound c)

/-- One more than the largest variable index used in a formula. -/
def CNF.bound : CNF → Nat
  | [] => 0
  | c :: φ => max (Clause.bound c) (CNF.bound φ)

/-- Number of literals written in the formula: its size. -/
def CNF.size : CNF → Nat
  | [] => 0
  | c :: φ => c.length + CNF.size φ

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

/-- Soundness: if the checker accepts any witness, the formula is satisfiable. -/
theorem check_sound (φ : CNF) (w : List Bool) (h : check φ w = true) : Satisfiable φ :=
  ⟨ofBits w, h⟩

/-- Completeness with a short witness: a satisfiable formula has an accepting
witness with exactly one bit per variable. -/
theorem check_complete (φ : CNF) (h : Satisfiable φ) :
    ∃ w : List Bool, w.length = CNF.bound φ ∧ check φ w = true := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨toBits σ (CNF.bound φ), toBits_length _ _, ?_⟩
  unfold check
  rw [CNF.eval_congr φ (fun v hv => ofBits_toBits σ (CNF.bound φ) v hv)]
  exact hσ

/-- **Satisfiable = has a short checkable witness.** -/
theorem sat_iff_short_witness (φ : CNF) :
    Satisfiable φ ↔ ∃ w : List Bool, w.length = CNF.bound φ ∧ check φ w = true :=
  ⟨check_complete φ, fun ⟨w, _, hw⟩ => check_sound φ w hw⟩

/-! ### The checker's cost: at most one look per literal -/

/-- Evaluate a clause, counting literal look-ups. -/
def Clause.evalCount (σ : Assignment) : Clause → Bool × Nat
  | [] => (false, 0)
  | l :: c =>
    if Lit.eval σ l then (true, 1)
    else let r := Clause.evalCount σ c; (r.1, r.2 + 1)

/-- Evaluate a formula, counting literal look-ups. -/
def CNF.evalCount (σ : Assignment) : CNF → Bool × Nat
  | [] => (true, 0)
  | c :: φ =>
    let r := Clause.evalCount σ c
    if r.1 then let s := CNF.evalCount σ φ; (s.1, r.2 + s.2)
    else (false, r.2)

theorem Clause.evalCount_fst (σ : Assignment) (c : Clause) :
    (Clause.evalCount σ c).1 = Clause.eval σ c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [Clause.evalCount, Clause.eval, List.any_cons] at ih ⊢
    cases hl : Lit.eval σ l <;> simp [ih]

theorem Clause.evalCount_snd_le (σ : Assignment) (c : Clause) :
    (Clause.evalCount σ c).2 ≤ c.length := by
  induction c with
  | nil => simp [Clause.evalCount]
  | cons l c ih =>
    simp only [Clause.evalCount]
    cases hl : Lit.eval σ l <;> simp <;> omega

/-- The counting checker computes the same answer as the plain one. -/
theorem CNF.evalCount_fst (σ : Assignment) (φ : CNF) :
    (CNF.evalCount σ φ).1 = CNF.eval σ φ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    have hc := Clause.evalCount_fst σ c
    simp only [CNF.evalCount, CNF.eval, List.all_cons] at ih ⊢
    rw [← hc]
    cases h : (Clause.evalCount σ c).1 <;> simp [ih]

/-- **Checking is linear:** the checker makes at most `size φ` literal look-ups. -/
theorem CNF.evalCount_snd_le (σ : Assignment) (φ : CNF) :
    (CNF.evalCount σ φ).2 ≤ CNF.size φ := by
  induction φ with
  | nil => simp [CNF.evalCount, CNF.size]
  | cons c φ ih =>
    have hc := Clause.evalCount_snd_le σ c
    simp only [CNF.evalCount, CNF.size]
    cases h : (Clause.evalCount σ c).1 <;> simp <;> omega

end PNP

#print axioms PNP.sat_iff_short_witness
#print axioms PNP.CNF.evalCount_snd_le
#print axioms PNP.CNF.evalCount_fst
