import AK3FactorWitnessTable
namespace AK3.FactorWitness
def run {G : Type} (O : Ops G) (assign : Fin 8 → G)
    (state : Array G) : List (Nat × Nat × Nat) → Array G
  | [] => state
  | (k,i,j)::ns =>
    let v := if k=0 then assign ⟨i%8,Nat.mod_lt _ (by decide)⟩
      else if k=1 then O.inv (assign ⟨i%8,Nat.mod_lt _ (by decide)⟩)
      else if k=2 then O.mul (state[i]?.getD O.one) (state[j]?.getD O.one)
      else if k=3 then O.inv (state[i]?.getD O.one) else O.one
    run O assign (state.push v) ns

theorem map_run {G H : Type} (O : Ops G) (P : Ops H)
    (f : G → H) (h1 : f O.one=P.one)
    (hm : ∀ x y, f (O.mul x y)=P.mul (f x) (f y))
    (hi : ∀ x, f (O.inv x)=P.inv (f x))
    (assign : Fin 8 → G)
    (state : Array G) (ns : List (Nat × Nat × Nat)) :
    (run O assign state ns).map f = run P (f ∘ assign) (state.map f) ns := by
  have lookup (a : Array G) (i : Nat) :
      f (a[i]?.getD O.one)=(a.map f)[i]?.getD P.one := by
    rw [Array.getElem?_map]
    cases a[i]? <;> simp [h1]
  induction ns generalizing state with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,i,j⟩ := x
    simp only [run, ih, Array.map_push,Function.comp_apply]
    split_ifs <;> first | rfl | simp only [hm, hi, lookup, h1]

def evalWith {G : Type} (O : Ops G) (a : Fin 8 → G)
    (ns : List (Nat × Nat × Nat)) (roots : Nat × Nat × Nat) : G :=
  let vals := run O a #[] ns
  O.mul (O.mul (vals[roots.1]?.getD O.one) (vals[roots.2.1]?.getD O.one))
    (vals[roots.2.2]?.getD O.one)

theorem evalWith_map {G H : Type} (O : Ops G) (P : Ops H)
    (f : G → H) (h1 : f O.one=P.one)
    (hm : ∀ x y, f (O.mul x y)=P.mul (f x) (f y))
    (hi : ∀ x, f (O.inv x)=P.inv (f x)) (a : Fin 8 → G)
    (ns : List (Nat × Nat × Nat)) (roots : Nat × Nat × Nat) :
    f (evalWith O a ns roots) = evalWith P (f ∘ a) ns roots := by
  let v := run O a #[] ns
  have hv := map_run O P f h1 hm hi a #[] ns
  have hv' : v.map f = run P (f ∘ a) #[] ns := by
    simpa only [v, Array.map_empty] using hv
  have read (i : Nat) : f (v[i]?.getD O.one)=(v.map f)[i]?.getD P.one := by
    rw [Array.getElem?_map]
    cases v[i]? <;> simp [h1]
  unfold evalWith
  simp only [← hv',hm]
  exact congrArg₂ P.mul (congrArg₂ P.mul (read _) (read _)) (read _)


def evalProgram {G : Type} (O : Ops G) (a : Fin 8 → G) : G :=
  evalWith O a program.toList roots

theorem eval_map {G H : Type} (O : Ops G) (P : Ops H)
    (f : G → H) (h1 : f O.one=P.one)
    (hm : ∀ x y, f (O.mul x y)=P.mul (f x) (f y))
    (hi : ∀ x, f (O.inv x)=P.inv (f x)) (a : Fin 8 → G) :
    f (evalProgram O a) = evalProgram P (f ∘ a) :=
  evalWith_map O P f h1 hm hi a program.toList roots

end AK3.FactorWitness
