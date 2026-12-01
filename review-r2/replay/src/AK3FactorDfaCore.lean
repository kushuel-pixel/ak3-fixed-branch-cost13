import AK3FactorShortlistPeriods

namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

def pairAssignment (p : Nat × Nat) (z : Fin 8) : Code :=
  if z.val = 0 then code p.1 else if z.val = 5 then code p.2 else code 0

def readPair (p : Nat × Nat) (w : List Int) : Code :=
  readW codeOps (pairAssignment p) w

def key (ps : List (Nat × Nat)) (w : List Int) : List Code := ps.map (fun p => readPair p w)

def letterCode (p : Nat × Nat) (a : Int) : Code :=
  let g := pairAssignment p ⟨(a.natAbs-1)%8, Nat.mod_lt _ (by decide)⟩
  if a < 0 then codeOps.inv g else g

theorem readPair_cons (p : Nat × Nat) (a : Int) (w : List Int) :
    readPair p (a::w) = codeOps.mul (letterCode p a) (readPair p w) := rfl

def stepKey (ps : List (Nat × Nat)) (a : Int) (xs : List Code) : List Code :=
  List.zipWith codeOps.mul (ps.map (fun p => letterCode p a)) xs

theorem key_cons (ps : List (Nat × Nat)) (a : Int) (w : List Int) :
    key ps (a::w) = stepKey ps a (key ps w) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [key,stepKey,List.map_cons,List.zipWith_cons_cons,readPair_cons] at ih ⊢
    rw [ih]

def gateCovered (ps : List (Nat × Nat)) (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.1 = 2 → (g.2.1,g.2.2.1) ∈ ps

private theorem lookup_eq (ps : List (Nat × Nat)) (u v : List Int)
    (h : key ps u = key ps v) (p : Nat × Nat) (hp : p ∈ ps) :
    readPair p u = readPair p v := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    obtain ⟨h₁,h₂⟩ := List.cons.inj h
    rcases List.mem_cons.mp hp with heq | ht
    · simpa [heq] using h₁
    · exact ih h₂ ht

theorem test_key (ps : List (Nat × Nat)) (gs : List Gate) (rs : List Root) (ls : List Link)
    (hc : gateCovered ps gs) (u v : List Int) (huv : key ps u = key ps v) (r : Nat) :
    test u r gs rs ls = test v r gs rs ls := by
  have run_eq (i s : Nat) : runPlan u r i s gs = runPlan v r i s gs := by
    induction gs generalizing i s with
    | nil => rfl
    | cons g gs ih =>
      have hg : planValue u r s g = planValue v r s g := by
        rcases g with ⟨k,a,b,t⟩
        simp only [planValue]
        split_ifs with h0 h1 h2 h3 <;> try rfl
        have hh := lookup_eq ps u v huv (a,b) (hc (k,a,b,t) List.mem_cons_self h2)
        simp only [packed_ops_eq]
        exact congrArg (fun x => conjugateCode x (code t)) hh
      simp only [runPlan,hg]
      apply ih
      intro g' h' htag
      exact hc g' (List.mem_cons_of_mem _ h') htag
  simp only [test,readPairs,run_eq]

structure Machine where
  pairs : List (Nat × Nat)
  states : Array Nat
  edges : Array Nat
  flags : Array Nat
  reps : Array (List Int)
  size : Nat
  modulus : Nat

def digit (n width i : Nat) : Nat := (n >>> (width*i)) % (2^width)

def stateKey (M : Machine) (s : Nat) : List Code :=
  let width := 6*M.pairs.length
  let bits := digit (M.states[s/50]?.getD 0) width (s%50)
  (List.range M.pairs.length).map (fun i => code (slot bits i))

abbrev letter (c : Nat) : Int := alphabet[c]?.getD 0

def edge (M : Machine) (s c : Nat) : Nat :=
  let idx := 4*s+c
  digit (M.edges[idx/100]?.getD 0) 12 (idx%100)

def output (M : Machine) (s r : Nat) : Bool :=
  let bits := digit (M.flags[s/50]?.getD 0) 6 (s%50)
  bits.testBit r

def runMachine (M : Machine) (w : List Int) : Nat :=
  w.foldr (fun a s => edge M s (alphabet.idxOf a)) 0

def inAlphabet (w : List Int) : Prop := ∀ a ∈ w, a ∈ alphabet

def edgeCheck (M : Machine) (s c : Nat) : Bool :=
  let t := edge M s c
  t < M.size && stateKey M t == stepKey M.pairs (letter c) (stateKey M s)

def verdictCheck (M : Machine) (gs : List Gate) (rs : List Root) (ls : List Link)
    (s r : Nat) : Bool :=
  test (M.reps[s]?.getD []) r gs rs ls == output M s r

def keyCheck (M : Machine) (s : Nat) : Bool :=
  key M.pairs (M.reps[s]?.getD []) == stateKey M s

def checkState (M : Machine) (gs : List Gate) (rs : List Root) (ls : List Link)
    (s : Nat) : Bool :=
  keyCheck M s &&
  ((List.range 4).all (edgeCheck M s) && (List.range M.modulus).all (verdictCheck M gs rs ls s))

theorem letter_index (a : Int) (h : a ∈ alphabet) :
    alphabet.idxOf a < 4 ∧ letter (alphabet.idxOf a) = a := by
  change a ∈ [-1,1,-6,6] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h <;> subst a <;> decide +kernel

theorem run_correct (M : Machine) (gs : List Gate) (rs : List Root) (ls : List Link)
    (seed : 0 < M.size ∧ key M.pairs [] = stateKey M 0)
    (cert : ∀ s < M.size, checkState M gs rs ls s = true)
    (w : List Int) (hw : inAlphabet w) :
    runMachine M w < M.size ∧ key M.pairs w = stateKey M (runMachine M w) := by
  induction w with
  | nil => exact seed
  | cons a w ih =>
    have ha := letter_index a (hw a List.mem_cons_self)
    have ⟨hb,hk⟩ := ih fun b ht => hw b (List.mem_cons_of_mem _ ht)
    let s := runMachine M w
    have h := cert s hb
    simp only [checkState,Bool.and_eq_true] at h
    have hrow := List.all_eq_true.mp h.2.1 (alphabet.idxOf a) (List.mem_range.mpr ha.1)
    have hc : edge M s (alphabet.idxOf a) < M.size ∧
        stateKey M (edge M s (alphabet.idxOf a)) = stepKey M.pairs a (stateKey M s) := by
      simpa only [edgeCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,ha.2] using hrow
    change edge M s (alphabet.idxOf a) < M.size ∧
      key M.pairs (a::w) = stateKey M (edge M s (alphabet.idxOf a))
    exact ⟨hc.1,by rw [key_cons,hk,← hc.2]⟩

theorem output_correct (M : Machine) (gs : List Gate) (rs : List Root) (ls : List Link)
    (seed : 0 < M.size ∧ key M.pairs [] = stateKey M 0)
    (cover : gateCovered M.pairs gs)
    (cert : ∀ s < M.size, checkState M gs rs ls s = true)
    (w : List Int) (hw : inAlphabet w) (r : Nat) (hr : r < M.modulus) :
    test w r gs rs ls = output M (runMachine M w) r := by
  have ⟨hb,hk⟩ := run_correct M gs rs ls seed cert w hw
  let s := runMachine M w
  have h := cert s hb
  simp only [checkState,keyCheck,Bool.and_eq_true,beq_iff_eq] at h
  have ho := List.all_eq_true.mp h.2.2 r (List.mem_range.mpr hr)
  rw [test_key M.pairs gs rs ls cover w (M.reps[s]?.getD []) (hk.trans h.1.symm)]
  exact beq_iff_eq.mp ho

#print axioms output_correct
end AK3.FactorLower.Shortlist
