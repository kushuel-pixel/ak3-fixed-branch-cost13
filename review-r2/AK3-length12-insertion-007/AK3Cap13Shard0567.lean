import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix567 : List Int := [1,1,1,1,1,-6]
private def w567_0 : List Int := [6,6,-1,6,6,1,1,1,1,1,1,-6]
private theorem k567_0 : ClosedSkeleton12 w567_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w567_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w567_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w567_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w567_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w567_0 28 (by decide +kernel))
private def w567_1 : List Int := [-1,6,6,6,6,1,1,1,1,1,1,-6]
private theorem k567_1 : ClosedSkeleton12 w567_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_2 : List Int := [1,1,6,-1,-1,-6,1,1,1,1,1,-6]
private theorem k567_2 : ClosedSkeleton12 w567_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_3 : List Int := [1,6,-1,-6,-1,-6,1,1,1,1,1,-6]
private theorem k567_3 : ClosedSkeleton12 w567_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_4 : List Int := [-6,-1,6,6,1,-6,1,1,1,1,1,-6]
private theorem k567_4 : ClosedSkeleton12 w567_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_5 : List Int := [-1,-6,-6,1,-6,-6,1,1,1,1,1,-6]
private theorem k567_5 : ClosedSkeleton12 w567_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_6 : List Int := [1,1,6,-1,-1,6,1,1,1,1,1,-6]
private theorem k567_6 : ClosedSkeleton12 w567_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_7 : List Int := [1,6,-1,-6,-1,6,1,1,1,1,1,-6]
private theorem k567_7 : ClosedSkeleton12 w567_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_8 : List Int := [-6,-1,6,6,1,6,1,1,1,1,1,-6]
private theorem k567_8 : ClosedSkeleton12 w567_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_9 : List Int := [-1,-6,-6,1,6,6,1,1,1,1,1,-6]
private theorem k567_9 : ClosedSkeleton12 w567_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w567_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w567_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w567_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w567_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w567_9 28 (by decide +kernel))
def bucket567 : List (List Int) := [w567_0,w567_1,w567_2,w567_3,w567_4,w567_5,w567_6,w567_7,w567_8,w567_9]
private theorem cov567 : dfaShardWords suffix567 6 = bucket567 := by decide +kernel
theorem close567 (v : List Int) (hv : v ∈ dfaShardWords suffix567 6) : ClosedSkeleton12 v := by
  rw [cov567] at hv
  simp only [bucket567,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k567_0
  · exact hv.symm ▸ k567_1
  · exact hv.symm ▸ k567_2
  · exact hv.symm ▸ k567_3
  · exact hv.symm ▸ k567_4
  · exact hv.symm ▸ k567_5
  · exact hv.symm ▸ k567_6
  · exact hv.symm ▸ k567_7
  · exact hv.symm ▸ k567_8
  · exact hv.symm ▸ k567_9
#print axioms close567
end AK3.Cost13.Batch
