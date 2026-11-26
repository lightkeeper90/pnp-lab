/-
L03. Finding an answer is no harder than deciding whether one exists.

Branch: algorithms / logic.
Plain words: suppose someone hands us a perfect yes/no test that says whether
a puzzle can be solved at all. This file proves that asking that test one
question per variable is enough to build an actual solution, whenever the
puzzle has one. Each question is a puzzle no larger than the original, and
the solver uses the test on those n questions and nothing else.

Check it:  lean lean/L03_SearchToDecision.lean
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

/-! ### Two small tools: variable bounds and agreement on the variables used -/

theorem Clause.bound_le_iff (c : Clause) (n : Nat) :
    Clause.bound c ≤ n ↔ ∀ l, l ∈ c → l.var < n := by
  induction c with
  | nil => simp [Clause.bound]
  | cons l c ih =>
    simp only [Clause.bound, Nat.max_le, ih, List.mem_cons]
    constructor
    · intro h l' hl'
      rcases hl' with rfl | hl'
      · exact h.1
      · exact h.2 l' hl'
    · intro h
      exact ⟨h l (Or.inl rfl), fun l' hl' => h l' (Or.inr hl')⟩

/-- `CNF.bound φ ≤ n` says exactly that every variable in `φ` is below `n`. -/
theorem CNF.bound_le_iff (φ : CNF) (n : Nat) :
    CNF.bound φ ≤ n ↔ ∀ c, c ∈ φ → ∀ l, l ∈ c → l.var < n := by
  induction φ with
  | nil => simp [CNF.bound]
  | cons c φ ih =>
    simp only [CNF.bound, Nat.max_le, ih, Clause.bound_le_iff, List.mem_cons]
    constructor
    · intro h c' hc'
      rcases hc' with rfl | hc'
      · exact h.1
      · exact h.2 c' hc'
    · intro h
      exact ⟨h c (Or.inl rfl), fun c' hc' => h c' (Or.inr hc')⟩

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

/-! ### Setting one variable -/

/-- Literal `l` becomes true when variable `v` is set to `b`. -/
def Lit.madeTrue (v : Nat) (b : Bool) (l : Lit) : Bool := l.var == v && l.pos == b

/-- Literal `l` becomes false when variable `v` is set to `b`. -/
def Lit.madeFalse (v : Nat) (b : Bool) (l : Lit) : Bool := l.var == v && l.pos != b

/-- Delete from a clause the literals made false by setting `v` to `b`. -/
def Clause.assign (c : Clause) (v : Nat) (b : Bool) : Clause :=
  c.filter (fun l => !(Lit.madeFalse v b l))

/-- Set variable `v` to `b`: drop every clause that now contains a true
literal, and delete the false literals from the clauses that remain. -/
def assign : CNF → Nat → Bool → CNF
  | [], _, _ => []
  | c :: φ, v, b =>
    if c.any (Lit.madeTrue v b) then assign φ v b
    else Clause.assign c v b :: assign φ v b

theorem Clause.eval_of_madeTrue (σ : Assignment) (c : Clause) (v : Nat) (b : Bool)
    (hσ : σ v = b) (h : c.any (Lit.madeTrue v b) = true) : Clause.eval σ c = true := by
  rw [List.any_eq_true] at h
  obtain ⟨l, hl, hm⟩ := h
  unfold Clause.eval
  rw [List.any_eq_true]
  refine ⟨l, hl, ?_⟩
  simp [Lit.madeTrue] at hm
  obtain ⟨h1, h2⟩ := hm
  simp [Lit.eval, h1, h2, hσ]

theorem Clause.eval_assign (σ : Assignment) (c : Clause) (v : Nat) (b : Bool)
    (hσ : σ v = b) : Clause.eval σ (Clause.assign c v b) = Clause.eval σ c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    unfold Clause.assign at ih ⊢
    unfold Clause.eval at ih ⊢
    rw [List.filter_cons]
    cases hm : Lit.madeFalse v b l
    · simp only [Bool.not_false, if_true, List.any_cons, ih]
    · have hl : Lit.eval σ l = false := by
        simp [Lit.madeFalse] at hm
        obtain ⟨h1, h2⟩ := hm
        simp [Lit.eval, h1, hσ]
        exact fun h => h2 h.symm
      simp [List.any_cons, hl, ih]

/-- **Semantics of `assign`:** under any assignment that really gives `v` the
value `b`, the simplified formula has the same truth value as the original. -/
theorem CNF.eval_assign (σ : Assignment) (φ : CNF) (v : Nat) (b : Bool)
    (hσ : σ v = b) : CNF.eval σ (assign φ v b) = CNF.eval σ φ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [assign]
    cases h : c.any (Lit.madeTrue v b)
    · have hc := Clause.eval_assign σ c v b hσ
      simp only [CNF.eval, List.all_cons] at ih ⊢
      simp [hc, ih]
    · have hc := Clause.eval_of_madeTrue σ c v b hσ h
      simp only [CNF.eval, List.all_cons] at ih ⊢
      simp [hc, ih]

/-- Where the clauses of `assign φ v b` come from. -/
theorem mem_assign {φ : CNF} {v : Nat} {b : Bool} {c' : Clause}
    (h : c' ∈ assign φ v b) :
    ∃ c, c ∈ φ ∧ c.any (Lit.madeTrue v b) = false ∧ c' = Clause.assign c v b := by
  induction φ with
  | nil => simp [assign] at h
  | cons c φ ih =>
    simp only [assign] at h
    cases hc : c.any (Lit.madeTrue v b)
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

/-- Every literal left in `assign φ v b` was already in `φ`, and none of them
mentions the variable `v`. -/
theorem lit_of_mem_assign {φ : CNF} {v : Nat} {b : Bool} {c' : Clause} {l : Lit}
    (hc' : c' ∈ assign φ v b) (hl : l ∈ c') :
    l.var ≠ v ∧ ∃ c, c ∈ φ ∧ l ∈ c := by
  obtain ⟨c, hc, hany, rfl⟩ := mem_assign hc'
  unfold Clause.assign at hl
  rw [List.mem_filter] at hl
  obtain ⟨hlc, hmf⟩ := hl
  refine ⟨?_, c, hc, hlc⟩
  intro hv
  have hmt : Lit.madeTrue v b l = false := by
    cases hmt : Lit.madeTrue v b l
    · rfl
    · have : c.any (Lit.madeTrue v b) = true := List.any_eq_true.2 ⟨l, hlc, hmt⟩
      rw [hany] at this
      exact Bool.noConfusion this
  simp [Lit.madeFalse, hv] at hmf
  simp [Lit.madeTrue, hv] at hmt
  exact hmt hmf

/-- Setting the top variable lowers the variable bound by one. -/
theorem bound_assign (φ : CNF) (n : Nat) (b : Bool) (h : CNF.bound φ ≤ n + 1) :
    CNF.bound (assign φ n b) ≤ n := by
  rw [CNF.bound_le_iff] at h ⊢
  intro c' hc' l hl
  obtain ⟨hne, c, hc, hlc⟩ := lit_of_mem_assign hc' hl
  have := h c hc l hlc
  omega

theorem Clause.assign_length_le (c : Clause) (v : Nat) (b : Bool) :
    (Clause.assign c v b).length ≤ c.length := by
  unfold Clause.assign
  exact List.length_filter_le _ _

/-- Setting a variable never makes the formula larger. -/
theorem size_assign_le (φ : CNF) (v : Nat) (b : Bool) :
    CNF.size (assign φ v b) ≤ CNF.size φ := by
  induction φ with
  | nil => simp [assign]
  | cons c φ ih =>
    simp only [assign]
    have hc := Clause.assign_length_le c v b
    cases h : c.any (Lit.madeTrue v b)
    · simp only [Bool.false_eq_true, if_false, CNF.size]
      omega
    · simp only [if_true, CNF.size]
      omega

/-- Change an assignment at one variable. -/
def update (σ : Assignment) (v : Nat) (b : Bool) : Assignment :=
  fun x => if x = v then b else σ x

/-- A solution of the simplified formula gives a solution of the original. -/
theorem sat_of_sat_assign (φ : CNF) (v : Nat) (b : Bool)
    (h : Satisfiable (assign φ v b)) : Satisfiable φ := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨update σ v b, ?_⟩
  have hv : update σ v b v = b := by simp [update]
  rw [← CNF.eval_assign (update σ v b) φ v b hv]
  rw [CNF.eval_congr_mem (assign φ v b) (σ := update σ v b) (τ := σ)]
  · exact hσ
  · intro c hc l hl
    have hne := (lit_of_mem_assign hc hl).1
    simp [update, hne]

/-- **Splitting rule:** a formula is satisfiable exactly when it stays
satisfiable after setting `v` to `true` or after setting `v` to `false`. -/
theorem sat_iff_assign (φ : CNF) (v : Nat) :
    Satisfiable φ ↔ Satisfiable (assign φ v true) ∨ Satisfiable (assign φ v false) := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := h
    cases hv : σ v
    · exact Or.inr ⟨σ, by rw [CNF.eval_assign σ φ v false hv]; exact hσ⟩
    · exact Or.inl ⟨σ, by rw [CNF.eval_assign σ φ v true hv]; exact hσ⟩
  · intro h
    rcases h with h | h
    · exact sat_of_sat_assign φ v true h
    · exact sat_of_sat_assign φ v false h

/-! ### From a yes/no test to a solver -/

/-- The solver. `dec` is the yes/no test. For variables `n-1` down to `0`:
ask `dec` whether the formula stays satisfiable with the variable set to
`true`; if yes keep `true`, otherwise take `false`; simplify and continue.
The result lists the chosen bits for variables `0 .. n-1` in order. -/
def search (dec : CNF → Bool) : Nat → CNF → List Bool
  | 0, _ => []
  | n + 1, φ => search dec n (assign φ n (dec (assign φ n true))) ++ [dec (assign φ n true)]

/-- The questions the solver puts to `dec`, in the order it asks them. -/
def queries (dec : CNF → Bool) : Nat → CNF → List CNF
  | 0, _ => []
  | n + 1, φ => assign φ n true :: queries dec n (assign φ n (dec (assign φ n true)))

theorem search_length (dec : CNF → Bool) (n : Nat) (φ : CNF) :
    (search dec n φ).length = n := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih => simp [search, ih]

theorem ofBits_append_lt (w : List Bool) (b : Bool) (v : Nat) (h : v < w.length) :
    ofBits (w ++ [b]) v = ofBits w v := by
  induction w generalizing v with
  | nil => simp at h
  | cons a w ih =>
    cases v with
    | zero => rfl
    | succ v =>
      have := ih v (Nat.lt_of_succ_lt_succ h)
      simpa [ofBits] using this

theorem ofBits_append_eq (w : List Bool) (b : Bool) :
    ofBits (w ++ [b]) w.length = b := by
  induction w with
  | nil => rfl
  | cons a w _ => simp [ofBits]

/-- Core of the argument: with a correct test, if `φ` is satisfiable and uses
only variables below `n`, the bits returned by `search` pass the checker. -/
theorem search_correct (dec : CNF → Bool) (hdec : ∀ φ, dec φ = true ↔ Satisfiable φ)
    (n : Nat) (φ : CNF) (hb : CNF.bound φ ≤ n) (hs : Satisfiable φ) :
    check φ (search dec n φ) = true := by
  induction n generalizing φ with
  | zero =>
    obtain ⟨σ, hσ⟩ := hs
    unfold check
    rw [CNF.eval_congr φ (σ := ofBits (search dec 0 φ)) (τ := σ) (fun v hv => by omega)]
    exact hσ
  | succ n ih =>
    have hsat' : Satisfiable (assign φ n (dec (assign φ n true))) := by
      cases hd : dec (assign φ n true)
      · obtain ⟨σ, hσ⟩ := hs
        have hσn : σ n = false := by
          cases hn : σ n
          · rfl
          · exfalso
            have hst : Satisfiable (assign φ n true) :=
              ⟨σ, by rw [CNF.eval_assign σ φ n true hn]; exact hσ⟩
            rw [← hdec, hd] at hst
            exact Bool.noConfusion hst
        exact ⟨σ, by rw [CNF.eval_assign σ φ n false hσn]; exact hσ⟩
      · exact (hdec _).1 hd
    show check φ (search dec n (assign φ n (dec (assign φ n true))) ++ [dec (assign φ n true)]) = true
    generalize dec (assign φ n true) = b at hsat' ⊢
    have hb' : CNF.bound (assign φ n b) ≤ n := bound_assign φ n b hb
    have hrec := ih (assign φ n b) hb' hsat'
    have hlen := search_length dec n (assign φ n b)
    unfold check at hrec ⊢
    have hτn : ofBits (search dec n (assign φ n b) ++ [b]) n = b := by
      have := ofBits_append_eq (search dec n (assign φ n b)) b
      rw [hlen] at this
      exact this
    rw [← CNF.eval_assign _ φ n b hτn]
    rw [CNF.eval_congr (assign φ n b) (τ := ofBits (search dec n (assign φ n b)))]
    · exact hrec
    · intro v hv
      exact ofBits_append_lt _ b v (by omega)

/-- **Search reduces to decision.** Given a correct yes/no test `dec`, the
solver run on a satisfiable formula returns bits that pass the checker. -/
theorem search_finds (dec : CNF → Bool) (hdec : ∀ φ, dec φ = true ↔ Satisfiable φ)
    (φ : CNF) (hs : Satisfiable φ) :
    check φ (search dec (CNF.bound φ) φ) = true :=
  search_correct dec hdec (CNF.bound φ) φ (Nat.le_refl _) hs

/-- The answer has one bit per variable. -/
theorem search_finds_length (dec : CNF → Bool) (φ : CNF) :
    (search dec (CNF.bound φ) φ).length = CNF.bound φ :=
  search_length dec _ φ

/-- **Number of questions:** the solver asks exactly `n` of them. -/
theorem queries_length (dec : CNF → Bool) (n : Nat) (φ : CNF) :
    (queries dec n φ).length = n := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih => simp [queries, ih]

/-- **Those questions are all the solver uses.** Any other test that gives the
same answers on the listed questions leads the solver to the same output. -/
theorem search_only_uses_queries (dec dec' : CNF → Bool) (n : Nat) (φ : CNF)
    (h : ∀ ψ, ψ ∈ queries dec n φ → dec' ψ = dec ψ) :
    search dec' n φ = search dec n φ := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    have h0 : dec' (assign φ n true) = dec (assign φ n true) :=
      h _ (by simp [queries])
    have h1 := ih (assign φ n (dec (assign φ n true)))
      (fun ψ hψ => h ψ (by simp [queries, hψ]))
    simp only [search, h0, h1]

/-- **The questions are no larger than the original formula.** -/
theorem queries_size_le (dec : CNF → Bool) (n : Nat) (φ : CNF) :
    ∀ ψ, ψ ∈ queries dec n φ → CNF.size ψ ≤ CNF.size φ := by
  induction n generalizing φ with
  | zero => intro ψ hψ; simp [queries] at hψ
  | succ n ih =>
    intro ψ hψ
    simp only [queries, List.mem_cons] at hψ
    rcases hψ with rfl | hψ
    · exact size_assign_le φ n true
    · have h1 := ih _ ψ hψ
      have h2 := size_assign_le φ n (dec (assign φ n true))
      omega

/-- The full procedure: one question to learn whether a solution exists, then
the solver. Returns `none` when the test says there is no solution. -/
def solve (dec : CNF → Bool) (φ : CNF) : Option (List Bool) :=
  if dec φ then some (search dec (CNF.bound φ) φ) else none

/-- Whatever `solve` returns passes the checker. -/
theorem solve_sound (dec : CNF → Bool) (hdec : ∀ φ, dec φ = true ↔ Satisfiable φ)
    (φ : CNF) (w : List Bool) (h : solve dec φ = some w) : check φ w = true := by
  unfold solve at h
  cases hd : dec φ
  · rw [hd] at h
    simp at h
  · rw [hd] at h
    simp at h
    rw [← h]
    exact search_finds dec hdec φ ((hdec φ).1 hd)

/-- `solve` returns an answer exactly when the formula is satisfiable. -/
theorem solve_isSome_iff (dec : CNF → Bool) (hdec : ∀ φ, dec φ = true ↔ Satisfiable φ)
    (φ : CNF) : (solve dec φ).isSome = true ↔ Satisfiable φ := by
  unfold solve
  rw [← hdec φ]
  cases dec φ <;> simp

end PNP

#print axioms PNP.search_finds
#print axioms PNP.search_correct
#print axioms PNP.CNF.eval_assign
#print axioms PNP.sat_iff_assign
#print axioms PNP.queries_length
#print axioms PNP.search_only_uses_queries
#print axioms PNP.queries_size_le
#print axioms PNP.solve_sound
#print axioms PNP.solve_isSome_iff
