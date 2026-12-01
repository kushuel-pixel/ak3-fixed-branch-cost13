import AK3FactorDfaCandidates
namespace AK3.Cost13.CoverOnly
open AK3.FactorLower.Shortlist
theorem leaves_depth_split (k n : Nat) (b : List Int) :
    leaves b (k+n) = (leaves b k).flatMap (fun w => leaves w n) := by
  induction k generalizing b with
  | zero => simp [leaves]
  | succ k ih =>
    simp only [Nat.succ_add, leaves, List.flatMap_assoc]
    apply congrArg (fun f : Nat → List (List Int) => (List.range 4).flatMap f)
    funext c
    split
    · simp
    · exact ih _
#print axioms leaves_depth_split
end AK3.Cost13.CoverOnly

