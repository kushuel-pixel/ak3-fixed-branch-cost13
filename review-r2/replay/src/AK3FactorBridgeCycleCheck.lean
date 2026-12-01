import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.LabelReplay.Grounding
noncomputable section

def checkCycleReceipt (i : Nat) (receipt : List Nat) (a b : Nat) : Bool :=
  lowLits (route i) && (takeRow lowIds (route i) receipt == some ((a,b),[]))

def CheckedCycle (i : Nat) : Prop :=
  ∀ (E : LeafEnv) (h : B), LeafOK E h →
    let p := idRow lowIds (route i)
    (nodeEval E p.1,nodeEval E p.2) = semanticRow h (regPerm E lowIds) (route i)

theorem checked_cycle (rev : ReverseAll) (i : Nat) (receipt : List Nat) (a b : Nat)
    (ok : checkCycleReceipt i receipt a b = true) : CheckedCycle i := by
  simp only [checkCycleReceipt,Bool.and_eq_true,beq_iff_eq] at ok
  have hl := ok.1
  simp only [lowLits,Bool.and_eq_true,decide_eq_true_eq] at hl
  intro E h leaf
  have he := follow_row rev lowIds (route i) (a,b) receipt [] ok.2
  dsimp only
  rw [← he]
  exact sem_row rev E h leaf lowIds (route i) hl.1.1.1.1
    (lit_terms hl.1.1.2) (lit_terms hl.1.2) (lit_terms hl.2) hl.1.1.1.2
    (a,b) receipt [] ok.2

#print axioms checked_cycle
end
end AK3.FactorBridge
