import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix390 : List Int := [-1,-6,1,-6,-6,1]
private def w390_0 : List Int := [6,-1,-6,1,-6,-1,-1,-6,1,-6,-6,1]
private theorem k390_0 : ClosedSkeleton12 w390_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w390_1 : List Int := [6,-1,6,1,-6,-1,-1,-6,1,-6,-6,1]
private theorem k390_1 : ClosedSkeleton12 w390_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w390_2 : List Int := [-1,-6,-1,-1,6,-1,-1,-6,1,-6,-6,1]
private theorem k390_2 : ClosedSkeleton12 w390_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w390_3 : List Int := [-1,6,1,-6,-1,-6,-1,-6,1,-6,-6,1]
private theorem k390_3 : ClosedSkeleton12 w390_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w390_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w390_3 28 (by decide +kernel))
private def w390_4 : List Int := [-1,6,1,6,-1,-6,-1,-6,1,-6,-6,1]
private theorem k390_4 : ClosedSkeleton12 w390_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w390_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w390_4 28 (by decide +kernel))
private def w390_5 : List Int := [1,6,-1,-6,1,-6,-1,-6,1,-6,-6,1]
private theorem k390_5 : ClosedSkeleton12 w390_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w390_6 : List Int := [6,6,1,1,-6,-6,-1,-6,1,-6,-6,1]
private theorem k390_6 : ClosedSkeleton12 w390_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w390_7 : List Int := [-6,-1,-1,-1,-1,6,-1,-6,1,-6,-6,1]
private theorem k390_7 : ClosedSkeleton12 w390_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket390 : List (List Int) := [w390_0,w390_1,w390_2,w390_3,w390_4,w390_5,w390_6,w390_7]
private theorem cov390 : dfaShardWords suffix390 6 = bucket390 := by decide +kernel
theorem close390 (v : List Int) (hv : v ∈ dfaShardWords suffix390 6) : ClosedSkeleton12 v := by
  rw [cov390] at hv
  simp only [bucket390,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k390_0
  · exact hv.symm ▸ k390_1
  · exact hv.symm ▸ k390_2
  · exact hv.symm ▸ k390_3
  · exact hv.symm ▸ k390_4
  · exact hv.symm ▸ k390_5
  · exact hv.symm ▸ k390_6
  · exact hv.symm ▸ k390_7
#print axioms close390
end AK3.Cost13.Batch
