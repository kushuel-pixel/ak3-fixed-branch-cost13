import AK3Cap13Group00
import AK3Cap13Group01
import AK3Cap13Group02
import AK3Cap13Group03
import AK3Cap13Group04
import AK3Cap13Group05
import AK3Cap13Group06
import AK3Cap13Group07
import AK3Cap13Group08
import AK3Cap13Group09
import AK3Cap13Group10
import AK3Cap13Group11
import AK3Cap13Group12
import AK3Cap13Group13
import AK3Cap13Group14
import AK3Cap13Group15
import AK3Cap13Group16
import AK3Cap13Group17
import AK3Cap13Group18
import AK3Cap13Group19
import AK3Cap13Group20
import AK3Cap13Group21
import AK3Cap13Group22
import AK3Cap13Group23
import AK3Cap13Group24
import AK3Cap13Group25
import AK3Cap13Group26
import AK3Cap13Group27
import AK3Cap13Group28
import AK3Cap13Group29
import AK3Cap13Group30
import AK3Cap13Group31
import AK3Cap13Group32
import AK3Cap13Group33
import AK3Cap13Group34
import AK3Cap13Group35
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
open AK3.LabelReplay.Grounding
def allBuckets : List (List Int) := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25 ++ group26 ++ group27 ++ group28 ++ group29 ++ group30 ++ group31 ++ group32 ++ group33 ++ group34 ++ group35
theorem bucketCover : leaves [] 6 = allBuckets := by decide +kernel
theorem original_requires_cost13_kernel (j : Int) (d : B) (w : List AK3.FactorLower.Signed)
    (sol : compareZ j d = target (liftedInput w)) : 13 ≤ (reducedInput w).length := by
  apply original_requires_cost13_of_selected 6 (by decide) _ j d w sol
  intro b hb v hv
  rw [bucketCover] at hb
  simp only [allBuckets,List.mem_append] at hb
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
