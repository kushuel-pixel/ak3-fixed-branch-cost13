import AK3PSLSevenGeneric
import AK3Length12Shards

namespace AK3.FactorBridge
open AK3.FactorLower AK3.FactorLower.Shortlist AK3.LabelReplay.Grounding
open PSLSeven

/-- A witness can be two short projective computations, or a rejection
    from any of the existing checks for each of the five possible residues. -/
def ClosedSkeleton12 (v : List Int) : Prop :=
  (LFor v 4 ^ (2 : Nat) ≠ 1 ∧ LFor v 10 ^ (2 : Nat) ≠ 1) ∨
  (∀ r : Fin 30, r.val % 6 = 4 →
    third v r.val = false ∨ fourth v r.val = false ∨ fifth v r.val = false)

theorem closedSkeleton12_no_solution (j : Int) (d : B) (w : List Signed)
    (h : ClosedSkeleton12 (reducedInput w)) : compareZ j d ≠ target (liftedInput w) := by
  intro sol
  have hp := original_raw_passes j d w sol
  obtain ⟨hr,_⟩ := (two_tests_characterization _ (reducedInput_reduced w) _).mp
    ⟨(first_eq_full _ _).trans hp.1, (second_eq_full _ _).trans hp.2.1⟩
  rcases h with ⟨h4,h10⟩ | bad
  · exact no_solution_of_two_squares j d w _ rfl hr h4 h10 sol
  · rcases bad _ hr with c|c|c
    · exact Bool.false_ne_true (c.symm.trans hp.2.2.1)
    · exact Bool.false_ne_true (c.symm.trans hp.2.2.2.1)
    · exact Bool.false_ne_true (c.symm.trans hp.2.2.2.2)

def dfaShardWords (b : List Int) (k : Nat) : List (List Int) :=
  collectExact12 b (runMachine M0 b) (runMachine M1 b) (12-k)

theorem original_requires_cost13_of_selected (k : Nat) (hk : k ≤ 12)
    (checks : ∀ b ∈ leaves [] k, ∀ v ∈ dfaShardWords b k, ClosedSkeleton12 v)
    (j : Int) (d : B) (w : List Signed)
    (sol : compareZ j d = target (liftedInput w)) :
    13 ≤ (reducedInput w).length := by
  by_contra h
  have lo := original_requires_reduced_cost_twelve j d w sol
  have hlen : (reducedInput w).length = 12 := by omega
  let a := reducedInput w
  let r := inputResidue w
  have hp : RawPasses a r := original_raw_passes j d w sol
  obtain ⟨_,ha⟩ := (two_tests_characterization a (reducedInput_reduced w) r.val).mp
    ⟨(first_eq_full a r).trans hp.1,(second_eq_full a r).trans hp.2.1⟩
  let pre := a.take (12-k)
  let b := a.drop (12-k)
  have eq : pre ++ b = a := List.take_append_drop _ _
  have lev : pre.length = 12-k := by simp [pre,a,hlen]
  have bl : b.length = k := by simp [b,a,hlen]; omega
  have strip (u v : List Int) (hu : Reduced (u++v)) : Reduced v := by
    induction u with
    | nil => exact hu
    | cons a us ih => exact ih hu.2.2
  have bm : b ∈ leaves [] k := by
    have e := leaves_cover b [] (by simpa using strip pre b (eq ▸ reducedInput_reduced w))
    simpa only [List.append_nil,bl] using e
  have am := collectExact12_cover pre b (eq ▸ reducedInput_reduced w) (eq ▸ ha)
  rw [eq,lev] at am
  exact closedSkeleton12_no_solution j d w (checks b bm a am) sol

#print axioms original_requires_cost13_of_selected
end AK3.FactorBridge
