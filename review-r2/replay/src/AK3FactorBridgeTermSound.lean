import AK3FactorBridgeRead

namespace AK3.FactorBridge
open AK3.FactorWitness
open AK3.LabelReplay AK3.LabelReplay.Grounding AK3.LabelReplay.Grounding.EndoLimit
noncomputable section
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

def unknownAt (d : B) (i : Nat) : Perm5 :=
  liftArray (tuple i) (unknownRead d)

def knownAt (h : B) (i : Nat) : Perm5 :=
  liftArray (tuple i) (target h)

def atom (h : B) (low : Nat → Perm5) (x y : Perm5) (k j : Nat) : Perm5 :=
  if k=0 then knownAt h j else if k=1 then low j else if k=2 then x else y

def termProd (h : B) (low : Nat → Perm5) (x y : Perm5) :
    List (Nat × Nat × Nat) → Perm5
  | [] => 1
  | (g,k,j)::xs =>
    let a := decode (code g)
    (a * (atom h low x y k j)⁻¹ * a⁻¹) * termProd h low x y xs

def lowCorrect (d : B) (i : Nat) (low : Nat → Perm5) : Prop :=
  ∀ j < i, (route j).cross = 8 → unknownAt d (route j).here = low j

theorem atom_sound (e : ℤ) (d h : B) (sol : compareZ e d = target h)
    (i : Nat) (flag : Bool) (x y k j : Nat) (a : Fin 8 → Code)
    (v : Nat → Perm5) (hv : lowCorrect d i v)
    (b : checkGuard i flag x y k j a = true) :
    liftArray a (unknownRead d) = atom h v (unknownAt d x) (unknownAt d y) k j := by
  by_cases h0 : k = 0
  · simp only [checkGuard,atom,h0,ite_true,Bool.and_eq_true] at b ⊢
    have ha := equalAssign_sound b.1.1
    have ⟨hm,hn⟩ := powers_sound a b.1.2
    have hs := safe_target e d h (liftArray a) hm hn (last_sound a b.2) sol
    exact hs.trans (congrArg (fun f => liftArray f (target h)) ha)
  by_cases h1 : k = 1
  · simp only [checkGuard,atom,h0,h1,show ¬ (1 : Nat) = 0 from by decide,ite_true,ite_false,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at b ⊢
    have ha := equalAssign_sound b.2
    exact (congrArg (fun f => liftArray f (unknownRead d)) ha).trans (hv j b.1.1 b.1.2)
  by_cases h2 : k = 2
  · simp only [checkGuard,atom,h0,h1,h2,show ¬ (2 : Nat) = 0 from by decide, show ¬ (2 : Nat) = 1 from by decide,ite_true,ite_false] at b ⊢
    exact congrArg (fun f => liftArray f (unknownRead d)) (equalAssign_sound b)
  by_cases h3 : k = 3
  · simp only [checkGuard,atom,h0,h1,h2,h3,show ¬ (3 : Nat) = 0 from by decide,
      show ¬ (3 : Nat) = 1 from by decide, show ¬ (3 : Nat) = 2 from by decide,ite_true,ite_false,Bool.and_eq_true] at b ⊢
    exact congrArg (fun f => liftArray f (unknownRead d)) (equalAssign_sound b.2)
  · simp only [checkGuard,h0,h1,h2,h3,ite_false,Bool.false_eq_true] at b

theorem readTerms_sound (e : ℤ) (d h : B) (sol : compareZ e d = target h)
    (i : Nat) (flag real : Bool) (x y depth : Nat)
    (v : Nat → Perm5) (hv : lowCorrect d i v) (xs : List (Nat × Nat × Nat)) :
    ∀ (n : Nat) (a : Fin 8 → Code) (g : Code),
      inspectTerms i flag real x y depth n a g xs = true →
      n+xs.length = 8 ∧
      expandedFactors truncatedShift edgeRB (unknownRead d) (liftArray a) (decode g) xs.length =
        termProd h v (unknownAt d x) (unknownAt d y) xs := by
  induction xs with
  | nil =>
    intro n a g hh
    exact ⟨by simpa [inspectTerms,beq_iff_eq] using hh,rfl⟩
  | cons u xs ih =>
    rcases u with ⟨p,k,j⟩
    intro n a g hh
    simp only [inspectTerms,Bool.and_eq_true] at hh
    obtain ⟨⟨⟨hg,_⟩,ha⟩,ht⟩ := hh
    have hgd : g = code p := beq_iff_eq.mp hg
    have hx := atom_sound e d h sol i flag x y k j a v hv ha
    obtain ⟨hs,hr⟩ := ih (n+1) (AK3.FactorWitness.shift codeOps a)
      (codeOps.mul g (readW codeOps a rWord)) ht
    refine ⟨by simp only [List.length_cons]; omega,?_⟩
    rw [shift_lift,decode_mul,edge_read] at hr
    rw [hgd] at hr
    simp only [List.length_cons,expandedFactors,hr,hgd,hx,termProd]

theorem row_raw_equation (e : ℤ) (d h : B) (sol : compareZ e d = target h)
    (i next : Nat) (ok : inspectRow i next = true)
    (v : Nat → Perm5) (hv : lowCorrect d i v) :
    let row := route i
    let x := unknownAt d row.here
    let y := unknownAt d (route next).here
    let R := decode (code row.edge)
    R * termProd h v x y row.right * R⁻¹ * (termProd h v x y row.left)⁻¹ =
      knownAt h row.here := by
  simp only [inspectRow,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hp,he⟩,ht⟩,hr⟩ := ok
  let row := route i
  let f := tuple row.here
  have ⟨hm,hn⟩ := powers_sound f hp
  have hh := compare_read e d h (liftArray f) hm hn sol
  have he' : liftArray f edgeRB = decode (code row.edge) := by
    rw [← edge_read,beq_iff_eq.mp he]
  obtain ⟨hl,el⟩ := readTerms_sound e d h sol i (row.cross==8) false
    row.here (route next).here row.cross v hv row.left 0 f (code 0) ht
  obtain ⟨hr,er⟩ := readTerms_sound e d h sol i (row.cross==8) true
    row.here (route next).here row.cross v hv row.right 0 (realShift codeOps f) (code 0) hr
  simp only [Nat.zero_add] at hl hr
  rw [hl,show decode (code 0) = 1 from decode_one] at el
  rw [hr,real_shift_lift,show decode (code 0) = 1 from decode_one] at er
  rw [he',er,el] at hh
  exact hh

#print axioms atom_sound
#print axioms readTerms_sound
#print axioms row_raw_equation
end
end AK3.FactorBridge
