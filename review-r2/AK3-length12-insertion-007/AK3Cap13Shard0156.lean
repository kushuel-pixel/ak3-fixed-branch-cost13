import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix156 : List Int := [1,1,-6,-6,-6,-1]
private def w156_0 : List Int := [-6,-1,-6,-6,1,1,1,1,-6,-6,-6,-1]
private theorem k156_0 : ClosedSkeleton12 w156_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_1 : List Int := [-1,6,6,1,6,1,1,1,-6,-6,-6,-1]
private theorem k156_1 : ClosedSkeleton12 w156_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_2 : List Int := [1,6,-1,-1,-1,-6,1,1,-6,-6,-6,-1]
private theorem k156_2 : ClosedSkeleton12 w156_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_3 : List Int := [-6,-6,1,6,-1,-6,1,1,-6,-6,-6,-1]
private theorem k156_3 : ClosedSkeleton12 w156_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w156_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w156_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w156_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w156_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w156_3 28 (by decide +kernel))
private def w156_4 : List Int := [1,6,1,1,1,-6,1,1,-6,-6,-6,-1]
private theorem k156_4 : ClosedSkeleton12 w156_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_5 : List Int := [6,1,6,1,1,-6,1,1,-6,-6,-6,-1]
private theorem k156_5 : ClosedSkeleton12 w156_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_6 : List Int := [-1,-1,-6,-1,-6,-6,1,1,-6,-6,-6,-1]
private theorem k156_6 : ClosedSkeleton12 w156_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w156_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w156_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w156_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w156_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w156_6 28 (by decide +kernel))
private def w156_7 : List Int := [-1,-1,-6,1,-6,-6,1,1,-6,-6,-6,-1]
private theorem k156_7 : ClosedSkeleton12 w156_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_8 : List Int := [1,-6,-1,-1,-1,6,1,1,-6,-6,-6,-1]
private theorem k156_8 : ClosedSkeleton12 w156_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_9 : List Int := [1,-6,1,1,1,6,1,1,-6,-6,-6,-1]
private theorem k156_9 : ClosedSkeleton12 w156_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket156 : List (List Int) := [w156_0,w156_1,w156_2,w156_3,w156_4,w156_5,w156_6,w156_7,w156_8,w156_9]
private theorem cov156 : dfaShardWords suffix156 6 = bucket156 := by decide +kernel
theorem close156 (v : List Int) (hv : v ∈ dfaShardWords suffix156 6) : ClosedSkeleton12 v := by
  rw [cov156] at hv
  simp only [bucket156,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k156_0
  · exact hv.symm ▸ k156_1
  · exact hv.symm ▸ k156_2
  · exact hv.symm ▸ k156_3
  · exact hv.symm ▸ k156_4
  · exact hv.symm ▸ k156_5
  · exact hv.symm ▸ k156_6
  · exact hv.symm ▸ k156_7
  · exact hv.symm ▸ k156_8
  · exact hv.symm ▸ k156_9
#print axioms close156
end AK3.Cost13.Batch
