import AK3FactorBridgeSemShape
import AK3FactorBridgeInputReduced
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.LabelReplay.Grounding
noncomputable section

def litTermsB (xs : List Term) : Bool := xs.all fun p => decide (p.1 < 60)

def lowLits (r : Route) : Bool :=
  decide (r.edge < 60 ∧ (mid r).1 < 60) && litTermsB r.left &&
    litTermsB r.right && litTermsB (pre r)

def checkLowReceipt (i : Nat) (receipt : List Nat) (z : Nat) : Bool :=
  lowLits (route i) && (lowIds[i]?.getD badId == z) &&
    (takeRow lowIds (route i) receipt == some ((0,z),[]))

def CheckedLow (i : Nat) : Prop :=
  ∀ (E : LeafEnv) (h : B), LeafOK E h →
    regPerm E lowIds i = (semanticRow h (regPerm E lowIds) (route i)).2

theorem lit_terms {xs : List Term} (ok : litTermsB xs = true) :
    termLiterals xs := by
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp ok q hq)

theorem checked_low (rev : ReverseAll) (i : Nat) (receipt : List Nat) (z : Nat)
    (ok : checkLowReceipt i receipt z = true) : CheckedLow i := by
  simp only [checkLowReceipt,Bool.and_eq_true,beq_iff_eq] at ok
  have hl := ok.1.1
  simp only [lowLits,Bool.and_eq_true,decide_eq_true_eq] at hl
  intro E h leaf
  have hz : regPerm E lowIds i = nodeEval E z := congrArg (nodeEval E) ok.1.2
  rw [hz]
  have hval := sem_row rev E h leaf lowIds (route i) hl.1.1.1.1
    (lit_terms hl.1.1.2) (lit_terms hl.1.2) (lit_terms hl.2) hl.1.1.1.2
    (0,z) receipt [] ok.2
  exact congrArg Prod.snd hval

#print axioms checked_low
end
end AK3.FactorBridge
