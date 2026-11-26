/-
L08. Long clauses can be traded for clauses of at most three literals.

Branch: combinatorics, reductions.
Plain words: a rule with many options, "a or b or c or d or ...", can be cut
into two shorter rules by inventing one new helper switch y: "a or b or y" and
"not y or c or d or ...". We prove the cut loses nothing and adds nothing: the
old rule can be met exactly when both new rules can be met for some setting of
y. Repeating the cut gives a function `to3` that rewrites any puzzle into one
whose rules all have at most three options, and we prove the new puzzle has a
solution exactly when the old one does, and that it is not much bigger.

Check it:  lean lean/L08_ThreeSat.lean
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

/-- `σ` with the variable `y` set to `b`. -/
def update (σ : Assignment) (y : Nat) (b : Bool) : Assignment :=
  fun v => if v = y then b else σ v

/-- Every variable of the clause is below `m`. -/
def Clause.Below (m : Nat) (c : Clause) : Prop := ∀ l, l ∈ c → l.var < m

/-- Every variable of the formula is below `m`. -/
def CNF.Below (m : Nat) (φ : CNF) : Prop := ∀ c, c ∈ φ → Clause.Below m c

/-! ### Small evaluation facts -/

theorem update_same (σ : Assignment) (y : Nat) (b : Bool) : update σ y b y = b := by
  simp [update]

theorem update_ne (σ : Assignment) (y : Nat) (b : Bool) (v : Nat) (h : v ≠ y) :
    update σ y b v = σ v := by
  simp [update, h]

theorem Lit.eval_pos (σ : Assignment) (y : Nat) : Lit.eval σ ⟨y, true⟩ = σ y := by
  cases h : σ y <;> simp [Lit.eval, h]

theorem Lit.eval_neg (σ : Assignment) (y : Nat) : Lit.eval σ ⟨y, false⟩ = !σ y := by
  cases h : σ y <;> simp [Lit.eval, h]

theorem Clause.eval_nil (σ : Assignment) : Clause.eval σ [] = false := rfl

theorem Clause.eval_cons (σ : Assignment) (l : Lit) (c : Clause) :
    Clause.eval σ (l :: c) = (Lit.eval σ l || Clause.eval σ c) := by
  simp [Clause.eval]

theorem CNF.eval_nil (σ : Assignment) : CNF.eval σ [] = true := rfl

theorem CNF.eval_cons (σ : Assignment) (c : Clause) (φ : CNF) :
    CNF.eval σ (c :: φ) = (Clause.eval σ c && CNF.eval σ φ) := by
  simp [CNF.eval]

theorem CNF.eval_append (σ : Assignment) (φ ψ : CNF) :
    CNF.eval σ (φ ++ ψ) = (CNF.eval σ φ && CNF.eval σ ψ) := by
  simp [CNF.eval, List.all_append]

/-- Two assignments that agree on the variables of a clause give it the same value. -/
theorem Clause.eval_congr {σ τ : Assignment} (c : Clause)
    (h : ∀ l, l ∈ c → σ l.var = τ l.var) : Clause.eval σ c = Clause.eval τ c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have hl : σ l.var = τ l.var := h l (by simp)
    have hc : Clause.eval σ c = Clause.eval τ c := ih (fun m hm => h m (by simp [hm]))
    rw [Clause.eval_cons, Clause.eval_cons, hc]
    unfold Lit.eval
    rw [hl]

theorem CNF.eval_congr {σ τ : Assignment} (φ : CNF)
    (h : ∀ c, c ∈ φ → ∀ l, l ∈ c → σ l.var = τ l.var) : CNF.eval σ φ = CNF.eval τ φ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    have hc : Clause.eval σ c = Clause.eval τ c := Clause.eval_congr c (h c (by simp))
    have hφ : CNF.eval σ φ = CNF.eval τ φ := ih (fun d hd => h d (by simp [hd]))
    rw [CNF.eval_cons, CNF.eval_cons, hc, hφ]

theorem Clause.eval_congr_below {σ τ : Assignment} {m : Nat} (c : Clause)
    (hc : Clause.Below m c) (h : ∀ v, v < m → σ v = τ v) :
    Clause.eval σ c = Clause.eval τ c :=
  Clause.eval_congr c (fun l hl => h l.var (hc l hl))

theorem CNF.eval_congr_below {σ τ : Assignment} {m : Nat} (φ : CNF)
    (hφ : CNF.Below m φ) (h : ∀ v, v < m → σ v = τ v) :
    CNF.eval σ φ = CNF.eval τ φ :=
  CNF.eval_congr φ (fun c hc l hl => h l.var (hφ c hc l hl))

/-! ### One cut (the minimum target) -/

/-- **One cut, direction 1.** Any assignment that satisfies both new clauses
`[l₁, l₂, y]` and `(not y) :: rest` satisfies the original `l₁ :: l₂ :: rest`. -/
theorem split_sound (σ : Assignment) (l₁ l₂ : Lit) (rest : Clause) (y : Nat)
    (h₁ : Clause.eval σ [l₁, l₂, ⟨y, true⟩] = true)
    (h₂ : Clause.eval σ (⟨y, false⟩ :: rest) = true) :
    Clause.eval σ (l₁ :: l₂ :: rest) = true := by
  simp only [Clause.eval_cons, Clause.eval_nil, Lit.eval_pos, Lit.eval_neg] at h₁ h₂ ⊢
  cases hA : Lit.eval σ l₁ <;> cases hB : Lit.eval σ l₂ <;> cases hY : σ y <;> simp_all

/-- **One cut, direction 2.** If `y` does not occur in `l₁ :: l₂ :: rest` and
`σ` satisfies that clause, then for some value `b` the assignment "σ with
y := b" satisfies both new clauses. -/
theorem split_complete (σ : Assignment) (l₁ l₂ : Lit) (rest : Clause) (y : Nat)
    (hy : ∀ l, l ∈ l₁ :: l₂ :: rest → l.var ≠ y)
    (h : Clause.eval σ (l₁ :: l₂ :: rest) = true) :
    ∃ b : Bool,
      Clause.eval (update σ y b) [l₁, l₂, ⟨y, true⟩] = true ∧
      Clause.eval (update σ y b) (⟨y, false⟩ :: rest) = true := by
  have e1 : ∀ b, Lit.eval (update σ y b) l₁ = Lit.eval σ l₁ := by
    intro b
    unfold Lit.eval
    rw [update_ne σ y b _ (hy l₁ (by simp))]
  have e2 : ∀ b, Lit.eval (update σ y b) l₂ = Lit.eval σ l₂ := by
    intro b
    unfold Lit.eval
    rw [update_ne σ y b _ (hy l₂ (by simp))]
  have er : ∀ b, Clause.eval (update σ y b) rest = Clause.eval σ rest := by
    intro b
    exact Clause.eval_congr rest (fun l hl => update_ne σ y b _ (hy l (by simp [hl])))
  refine ⟨!(Lit.eval σ l₁ || Lit.eval σ l₂), ?_⟩
  simp only [Clause.eval_cons, Clause.eval_nil, Lit.eval_pos, Lit.eval_neg, update_same,
    e1, e2, er] at h ⊢
  cases hA : Lit.eval σ l₁ <;> cases hB : Lit.eval σ l₂ <;> simp_all

/-! ### Repeating the cut on one clause -/

/-- `chain n a c` rewrites the clause `a :: c` into clauses of at most three
literals, using the helper variables `n, n+1, ...`. Clauses that already have
at most three literals are left alone. -/
def chain (n : Nat) (a : Lit) : Clause → CNF
  | [] => [[a]]
  | [b] => [[a, b]]
  | [b, c] => [[a, b, c]]
  | b :: c :: d :: rest => [a, b, ⟨n, true⟩] :: chain (n + 1) ⟨n, false⟩ (c :: d :: rest)

theorem Clause.below_nil (m : Nat) : Clause.Below m [] := by
  intro l hl
  cases hl

theorem Clause.below_cons (m : Nat) (l : Lit) (c : Clause) :
    Clause.Below m (l :: c) ↔ l.var < m ∧ Clause.Below m c := by
  constructor
  · intro h
    exact ⟨h l (by simp), fun k hk => h k (by simp [hk])⟩
  · intro ⟨h1, h2⟩ k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h1
    · exact h2 k hk

theorem Clause.Below.mono {m k : Nat} {c : Clause} (hmk : m ≤ k) (h : Clause.Below m c) :
    Clause.Below k c := fun l hl => Nat.lt_of_lt_of_le (h l hl) hmk

theorem CNF.below_nil (m : Nat) : CNF.Below m [] := by
  intro c hc
  cases hc

theorem CNF.below_cons (m : Nat) (c : Clause) (φ : CNF) :
    CNF.Below m (c :: φ) ↔ Clause.Below m c ∧ CNF.Below m φ := by
  constructor
  · intro h
    exact ⟨h c (by simp), fun d hd => h d (by simp [hd])⟩
  · intro ⟨h1, h2⟩ d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h1
    · exact h2 d hd

theorem CNF.Below.mono {m k : Nat} {φ : CNF} (hmk : m ≤ k) (h : CNF.Below m φ) :
    CNF.Below k φ := fun c hc => Clause.Below.mono hmk (h c hc)

/-- Any assignment satisfying the rewritten clauses satisfies the original clause. -/
theorem chain_sound : ∀ (c : Clause) (n : Nat) (a : Lit) (σ : Assignment),
    CNF.eval σ (chain n a c) = true → Clause.eval σ (a :: c) = true := by
  intro c
  induction c with
  | nil =>
    intro n a σ h
    simpa [chain, CNF.eval_cons, CNF.eval_nil] using h
  | cons b t ih =>
    intro n a σ h
    cases t with
    | nil => simpa [chain, CNF.eval_cons, CNF.eval_nil] using h
    | cons c t' =>
      cases t' with
      | nil => simpa [chain, CNF.eval_cons, CNF.eval_nil] using h
      | cons d rest =>
        simp only [chain, CNF.eval_cons, Bool.and_eq_true] at h
        exact split_sound σ a b (c :: d :: rest) n h.1 (ih (n + 1) ⟨n, false⟩ σ h.2)

/-- If the original clause is satisfied and uses only variables below `n`,
the helper variables can be set so that every rewritten clause is satisfied,
without touching any variable below `n`. -/
theorem chain_complete : ∀ (c : Clause) (n : Nat) (a : Lit) (σ : Assignment),
    a.var < n → Clause.Below n c → Clause.eval σ (a :: c) = true →
    ∃ τ : Assignment, (∀ v, v < n → τ v = σ v) ∧ CNF.eval τ (chain n a c) = true := by
  intro c
  induction c with
  | nil =>
    intro n a σ _ _ h
    exact ⟨σ, fun _ _ => rfl, by simpa [chain, CNF.eval_cons, CNF.eval_nil] using h⟩
  | cons b t ih =>
    intro n a σ ha hc h
    cases t with
    | nil => exact ⟨σ, fun _ _ => rfl, by simpa [chain, CNF.eval_cons, CNF.eval_nil] using h⟩
    | cons c t' =>
      cases t' with
      | nil => exact ⟨σ, fun _ _ => rfl, by simpa [chain, CNF.eval_cons, CNF.eval_nil] using h⟩
      | cons d rest =>
        have hfresh : ∀ l, l ∈ a :: b :: c :: d :: rest → l.var ≠ n := by
          intro l hl
          rcases List.mem_cons.mp hl with h1 | h1
          · rw [h1]
            omega
          · have := hc l h1
            omega
        obtain ⟨bit, hb1, hb2⟩ := split_complete σ a b (c :: d :: rest) n hfresh h
        have hb : b.var < n := hc b (by simp)
        have hc' : Clause.Below (n + 1) (c :: d :: rest) :=
          fun l hl => Nat.lt_succ_of_lt (hc l (by simp [hl]))
        obtain ⟨τ, hτ, hτc⟩ :=
          ih (n + 1) ⟨n, false⟩ (update σ n bit) (Nat.lt_succ_self n) hc' hb2
        refine ⟨τ, ?_, ?_⟩
        · intro v hv
          rw [hτ v (by omega)]
          exact update_ne σ n bit v (by omega)
        · have hfirst : Clause.eval τ [a, b, ⟨n, true⟩] =
              Clause.eval (update σ n bit) [a, b, ⟨n, true⟩] := by
            apply Clause.eval_congr_below (m := n + 1) _ _ hτ
            simp only [Clause.below_cons]
            exact ⟨by omega, by omega, Nat.lt_succ_self n, Clause.below_nil _⟩
          simp only [chain, CNF.eval_cons, Bool.and_eq_true]
          exact ⟨by rw [hfirst]; exact hb1, hτc⟩

/-- The rewritten clauses use only variables below `n + c.length`. -/
theorem chain_below : ∀ (c : Clause) (n : Nat) (a : Lit),
    a.var < n → Clause.Below n c → CNF.Below (n + c.length) (chain n a c) := by
  intro c
  induction c with
  | nil =>
    intro n a ha _
    simp only [chain, CNF.below_cons, Clause.below_cons]
    exact ⟨⟨by simp; omega, Clause.below_nil _⟩, CNF.below_nil _⟩
  | cons b t ih =>
    intro n a ha hc
    have hb : b.var < n := hc b (by simp)
    cases t with
    | nil =>
      simp only [chain, CNF.below_cons, Clause.below_cons]
      exact ⟨⟨by simp; omega, by simp; omega, Clause.below_nil _⟩, CNF.below_nil _⟩
    | cons c t' =>
      have hcv : c.var < n := hc c (by simp)
      cases t' with
      | nil =>
        simp only [chain, CNF.below_cons, Clause.below_cons]
        exact ⟨⟨by simp; omega, by simp; omega, by simp; omega, Clause.below_nil _⟩,
          CNF.below_nil _⟩
      | cons d rest =>
        have hc' : Clause.Below (n + 1) (c :: d :: rest) :=
          fun l hl => Nat.lt_succ_of_lt (hc l (by simp [hl]))
        have hrec := ih (n + 1) ⟨n, false⟩ (Nat.lt_succ_self n) hc'
        have e : n + (b :: c :: d :: rest).length = n + 1 + (c :: d :: rest).length := by
          simp only [List.length]
          omega
        rw [e]
        simp only [chain, CNF.below_cons, Clause.below_cons]
        exact ⟨⟨by omega, by omega, by simp; omega, Clause.below_nil _⟩, hrec⟩

/-- Every rewritten clause has at most three literals. -/
theorem chain_length : ∀ (c : Clause) (n : Nat) (a : Lit) (cl : Clause),
    cl ∈ chain n a c → cl.length ≤ 3 := by
  intro c
  induction c with
  | nil =>
    intro n a cl h
    simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at h
    rw [h]
    simp
  | cons b t ih =>
    intro n a cl h
    cases t with
    | nil =>
      simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at h
      rw [h]
      simp
    | cons c t' =>
      cases t' with
      | nil =>
        simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]
        simp
      | cons d rest =>
        simp only [chain, List.mem_cons] at h
        rcases h with h | h
        · rw [h]
          simp
        · exact ih (n + 1) ⟨n, false⟩ cl (by simpa using h)

/-- The rewriting produces at most one clause per literal of the original. -/
theorem chain_count : ∀ (c : Clause) (n : Nat) (a : Lit),
    (chain n a c).length ≤ c.length + 1 := by
  intro c
  induction c with
  | nil => intro n a; simp [chain]
  | cons b t ih =>
    intro n a
    cases t with
    | nil => simp [chain]
    | cons c t' =>
      cases t' with
      | nil => simp [chain]
      | cons d rest =>
        have := ih (n + 1) ⟨n, false⟩
        simp only [chain, List.length_cons] at this ⊢
        omega

/-! ### The whole formula (the stretch target) -/

/-- Rewrite every clause, giving each clause its own block of helper
variables starting at `n`. -/
def to3From (n : Nat) : CNF → CNF
  | [] => []
  | [] :: φ => [] :: to3From n φ
  | (a :: c) :: φ => chain n a c ++ to3From (n + c.length) φ

/-- The reduction: helper variables start just above the variables of `φ`. -/
def to3 (φ : CNF) : CNF := to3From (CNF.bound φ) φ

theorem to3From_sound : ∀ (φ : CNF) (n : Nat) (σ : Assignment),
    CNF.eval σ (to3From n φ) = true → CNF.eval σ φ = true := by
  intro φ
  induction φ with
  | nil => intro n σ h; rfl
  | cons c φ ih =>
    intro n σ h
    cases c with
    | nil =>
      simp only [to3From, CNF.eval_cons, Bool.and_eq_true] at h
      simp only [CNF.eval_cons, Bool.and_eq_true]
      exact ⟨h.1, ih n σ h.2⟩
    | cons a c =>
      simp only [to3From, CNF.eval_append, Bool.and_eq_true] at h
      simp only [CNF.eval_cons, Bool.and_eq_true]
      exact ⟨chain_sound c n a σ h.1, ih (n + c.length) σ h.2⟩

theorem to3From_complete : ∀ (φ : CNF) (n : Nat) (σ : Assignment),
    CNF.Below n φ → CNF.eval σ φ = true →
    ∃ τ : Assignment, (∀ v, v < n → τ v = σ v) ∧ CNF.eval τ (to3From n φ) = true := by
  intro φ
  induction φ with
  | nil => intro n σ _ _; exact ⟨σ, fun _ _ => rfl, rfl⟩
  | cons c φ ih =>
    intro n σ hbelow h
    rw [CNF.below_cons] at hbelow
    simp only [CNF.eval_cons, Bool.and_eq_true] at h
    cases c with
    | nil =>
      have hfalse := h.1
      simp [Clause.eval_nil] at hfalse
    | cons a c =>
      have ha : a.var < n := ((Clause.below_cons n a c).mp hbelow.1).1
      have hc : Clause.Below n c := ((Clause.below_cons n a c).mp hbelow.1).2
      obtain ⟨τ₁, hτ₁, hchain⟩ := chain_complete c n a σ ha hc h.1
      have hφ₁ : CNF.eval τ₁ φ = true := by
        rw [CNF.eval_congr_below φ hbelow.2 hτ₁]
        exact h.2
      obtain ⟨τ₂, hτ₂, hrest⟩ :=
        ih (n + c.length) τ₁ (CNF.Below.mono (Nat.le_add_right _ _) hbelow.2) hφ₁
      refine ⟨τ₂, ?_, ?_⟩
      · intro v hv
        rw [hτ₂ v (by omega)]
        exact hτ₁ v hv
      · simp only [to3From, CNF.eval_append, Bool.and_eq_true]
        refine ⟨?_, hrest⟩
        rw [CNF.eval_congr_below (chain n a c) (chain_below c n a ha hc) hτ₂]
        exact hchain

theorem Clause.below_bound (c : Clause) : Clause.Below (Clause.bound c) c := by
  induction c with
  | nil => exact Clause.below_nil _
  | cons l c ih =>
    rw [Clause.below_cons]
    exact ⟨by simp [Clause.bound]; omega,
      Clause.Below.mono (by simp [Clause.bound]; omega) ih⟩

theorem CNF.below_bound (φ : CNF) : CNF.Below (CNF.bound φ) φ := by
  induction φ with
  | nil => exact CNF.below_nil _
  | cons c φ ih =>
    rw [CNF.below_cons]
    exact ⟨Clause.Below.mono (by simp [CNF.bound]; omega) (Clause.below_bound c),
      CNF.Below.mono (by simp [CNF.bound]; omega) ih⟩

/-- **The reduction keeps satisfiability, both ways.** -/
theorem to3_sat (φ : CNF) : Satisfiable φ ↔ Satisfiable (to3 φ) := by
  constructor
  · intro ⟨σ, hσ⟩
    obtain ⟨τ, _, hτ⟩ := to3From_complete φ (CNF.bound φ) σ (CNF.below_bound φ) hσ
    exact ⟨τ, hτ⟩
  · intro ⟨σ, hσ⟩
    exact ⟨σ, to3From_sound φ (CNF.bound φ) σ hσ⟩

theorem to3From_length : ∀ (φ : CNF) (n : Nat) (cl : Clause),
    cl ∈ to3From n φ → cl.length ≤ 3 := by
  intro φ
  induction φ with
  | nil => intro n cl h; cases h
  | cons c φ ih =>
    intro n cl h
    cases c with
    | nil =>
      simp only [to3From, List.mem_cons] at h
      rcases h with h | h
      · rw [h]
        simp
      · exact ih n cl h
    | cons a c =>
      simp only [to3From, List.mem_append] at h
      rcases h with h | h
      · exact chain_length c n a cl h
      · exact ih (n + c.length) cl h

/-- **Every clause of the result has at most three literals.** -/
theorem to3_length (φ : CNF) (cl : Clause) (h : cl ∈ to3 φ) : cl.length ≤ 3 :=
  to3From_length φ (CNF.bound φ) cl h

theorem to3From_count : ∀ (φ : CNF) (n : Nat),
    (to3From n φ).length ≤ φ.length + CNF.size φ := by
  intro φ
  induction φ with
  | nil => intro n; simp [to3From, CNF.size]
  | cons c φ ih =>
    intro n
    cases c with
    | nil =>
      have := ih n
      simp only [to3From, List.length_cons, CNF.size] at this ⊢
      omega
    | cons a c =>
      have h1 := chain_count c n a
      have h2 := ih (n + c.length)
      simp only [to3From, List.length_append, List.length_cons, CNF.size] at h1 h2 ⊢
      omega

/-- **The result is small:** it has at most (number of clauses + number of
literals of the original) clauses. -/
theorem to3_count (φ : CNF) : (to3 φ).length ≤ φ.length + CNF.size φ :=
  to3From_count φ (CNF.bound φ)

end PNP

#print axioms PNP.split_sound
#print axioms PNP.split_complete
#print axioms PNP.to3_sat
#print axioms PNP.to3_length
#print axioms PNP.to3_count
