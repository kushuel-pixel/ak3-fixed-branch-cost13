import AK3Cap13CoverChecked
import AK3Cap13PackGroup00
import AK3Cap13PackGroup01
import AK3Cap13PackGroup02
import AK3Cap13PackGroup03
import AK3Cap13PackGroup04
import AK3Cap13PackGroup05
import AK3Cap13PackGroup06
import AK3Cap13PackGroup07
import AK3Cap13PackGroup08
import AK3Cap13PackGroup09
import AK3Cap13PackGroup10
import AK3Cap13PackGroup11
import AK3Cap13PackGroup12
import AK3Cap13PackGroup13
import AK3Cap13PackGroup14
import AK3Cap13PackGroup15
import AK3Cap13PackGroup16
import AK3Cap13PackGroup17
import AK3Cap13PackGroup18
import AK3Cap13PackGroup19
import AK3Cap13PackGroup20
import AK3Cap13PackGroup21
import AK3Cap13PackGroup22
import AK3Cap13PackGroup23
import AK3Cap13PackGroup24
import AK3Cap13PackGroup25
import AK3Cap13PackGroup26
import AK3Cap13PackGroup27
import AK3Cap13PackGroup28
import AK3Cap13PackGroup29
import AK3Cap13PackGroup30
import AK3Cap13PackGroup31
import AK3Cap13PackGroup32
import AK3Cap13PackGroup33
import AK3Cap13PackGroup34
import AK3Cap13PackGroup35
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
open AK3.LabelReplay.Grounding
def allBuckets : List (List Int) := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25 ++ group26 ++ group27 ++ group28 ++ group29 ++ group30 ++ group31 ++ group32 ++ group33 ++ group34 ++ group35
theorem bucketCover : leaves [] 6 = allBuckets := AK3.Cost13.CoverOnly.coverChecked
theorem original_requires_cost13_kernel (j : Int) (d : B) (w : List AK3.FactorLower.Signed)
    (sol : compareZ j d = target (liftedInput w)) : 13 ≤ (reducedInput w).length := by
  apply original_requires_cost13_of_selected 6 (by decide) _ j d w sol
  intro b hb v hv
  rw [bucketCover] at hb
  simp only [allBuckets,List.mem_append,or_assoc] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact groupClose0 b v h hv
  · exact groupClose1 b v h hv
  · exact groupClose2 b v h hv
  · exact groupClose3 b v h hv
  · exact groupClose4 b v h hv
  · exact groupClose5 b v h hv
  · exact groupClose6 b v h hv
  · exact groupClose7 b v h hv
  · exact groupClose8 b v h hv
  · exact groupClose9 b v h hv
  · exact groupClose10 b v h hv
  · exact groupClose11 b v h hv
  · exact groupClose12 b v h hv
  · exact groupClose13 b v h hv
  · exact groupClose14 b v h hv
  · exact groupClose15 b v h hv
  · exact groupClose16 b v h hv
  · exact groupClose17 b v h hv
  · exact groupClose18 b v h hv
  · exact groupClose19 b v h hv
  · exact groupClose20 b v h hv
  · exact groupClose21 b v h hv
  · exact groupClose22 b v h hv
  · exact groupClose23 b v h hv
  · exact groupClose24 b v h hv
  · exact groupClose25 b v h hv
  · exact groupClose26 b v h hv
  · exact groupClose27 b v h hv
  · exact groupClose28 b v h hv
  · exact groupClose29 b v h hv
  · exact groupClose30 b v h hv
  · exact groupClose31 b v h hv
  · exact groupClose32 b v h hv
  · exact groupClose33 b v h hv
  · exact groupClose34 b v h hv
  · exact groupClose35 b v h hv
#print axioms original_requires_cost13_kernel
end AK3.Cost13.Batch
