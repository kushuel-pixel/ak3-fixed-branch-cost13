import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix118 : List Int := [-6,-1,-6,1,-6,-1]
private def w118_0 : List Int := [-6,1,-6,-6,-6,-1,-6,-1,-6,1,-6,-1]
private theorem k118_0 : ClosedSkeleton12 w118_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_1 : List Int := [-6,1,6,6,6,-1,-6,-1,-6,1,-6,-1]
private theorem k118_1 : ClosedSkeleton12 w118_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_2 : List Int := [-1,-6,1,1,1,1,-6,-1,-6,1,-6,-1]
private theorem k118_2 : ClosedSkeleton12 w118_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_3 : List Int := [-6,-6,-6,-1,-6,1,-6,-1,-6,1,-6,-1]
private theorem k118_3 : ClosedSkeleton12 w118_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_4 : List Int := [6,6,6,-1,-6,1,-6,-1,-6,1,-6,-1]
private theorem k118_4 : ClosedSkeleton12 w118_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w118_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w118_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w118_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w118_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w118_4 28 (by decide +kernel))
private def w118_5 : List Int := [-6,-1,-6,-6,-6,1,-6,-1,-6,1,-6,-1]
private theorem k118_5 : ClosedSkeleton12 w118_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_6 : List Int := [-6,-1,6,6,6,1,-6,-1,-6,1,-6,-1]
private theorem k118_6 : ClosedSkeleton12 w118_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_7 : List Int := [-6,1,1,6,1,-6,-6,-1,-6,1,-6,-1]
private theorem k118_7 : ClosedSkeleton12 w118_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_8 : List Int := [6,-1,-6,1,-6,-6,-6,-1,-6,1,-6,-1]
private theorem k118_8 : ClosedSkeleton12 w118_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w118_9 : List Int := [6,-1,6,1,-6,-6,-6,-1,-6,1,-6,-1]
private theorem k118_9 : ClosedSkeleton12 w118_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket118 : List (List Int) := [w118_0,w118_1,w118_2,w118_3,w118_4,w118_5,w118_6,w118_7,w118_8,w118_9]
private theorem cov118 : dfaShardWords suffix118 6 = bucket118 := by decide +kernel
theorem close118 (v : List Int) (hv : v ∈ dfaShardWords suffix118 6) : ClosedSkeleton12 v := by
  rw [cov118] at hv
  simp only [bucket118,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k118_0
  · exact hv.symm ▸ k118_1
  · exact hv.symm ▸ k118_2
  · exact hv.symm ▸ k118_3
  · exact hv.symm ▸ k118_4
  · exact hv.symm ▸ k118_5
  · exact hv.symm ▸ k118_6
  · exact hv.symm ▸ k118_7
  · exact hv.symm ▸ k118_8
  · exact hv.symm ▸ k118_9
#print axioms close118
end AK3.Cost13.Batch
