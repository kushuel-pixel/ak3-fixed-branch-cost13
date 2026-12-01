import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix149 : List Int := [-6,-6,1,-6,-6,-1]
private def w149_0 : List Int := [-6,-1,-6,-1,-1,-1,-6,-6,1,-6,-6,-1]
private theorem k149_0 : ClosedSkeleton12 w149_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w149_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w149_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w149_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w149_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w149_0 28 (by decide +kernel))
private def w149_1 : List Int := [1,1,6,1,-6,-1,-6,-6,1,-6,-6,-1]
private theorem k149_1 : ClosedSkeleton12 w149_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_2 : List Int := [-1,6,1,-6,-6,-1,-6,-6,1,-6,-6,-1]
private theorem k149_2 : ClosedSkeleton12 w149_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_3 : List Int := [1,1,6,1,6,-1,-6,-6,1,-6,-6,-1]
private theorem k149_3 : ClosedSkeleton12 w149_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w149_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w149_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w149_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w149_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w149_3 28 (by decide +kernel))
private def w149_4 : List Int := [-1,6,1,6,6,-1,-6,-6,1,-6,-6,-1]
private theorem k149_4 : ClosedSkeleton12 w149_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_5 : List Int := [-6,-1,-6,1,1,1,-6,-6,1,-6,-6,-1]
private theorem k149_5 : ClosedSkeleton12 w149_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_6 : List Int := [-1,-1,6,-1,-6,1,-6,-6,1,-6,-6,-1]
private theorem k149_6 : ClosedSkeleton12 w149_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_7 : List Int := [1,6,-1,6,6,1,-6,-6,1,-6,-6,-1]
private theorem k149_7 : ClosedSkeleton12 w149_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_8 : List Int := [-6,-6,-6,-6,-1,-6,-6,-6,1,-6,-6,-1]
private theorem k149_8 : ClosedSkeleton12 w149_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_9 : List Int := [-1,-6,-6,-6,-6,-6,-6,-6,1,-6,-6,-1]
private theorem k149_9 : ClosedSkeleton12 w149_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket149 : List (List Int) := [w149_0,w149_1,w149_2,w149_3,w149_4,w149_5,w149_6,w149_7,w149_8,w149_9]
private theorem cov149 : dfaShardWords suffix149 6 = bucket149 := by decide +kernel
theorem close149 (v : List Int) (hv : v ∈ dfaShardWords suffix149 6) : ClosedSkeleton12 v := by
  rw [cov149] at hv
  simp only [bucket149,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k149_0
  · exact hv.symm ▸ k149_1
  · exact hv.symm ▸ k149_2
  · exact hv.symm ▸ k149_3
  · exact hv.symm ▸ k149_4
  · exact hv.symm ▸ k149_5
  · exact hv.symm ▸ k149_6
  · exact hv.symm ▸ k149_7
  · exact hv.symm ▸ k149_8
  · exact hv.symm ▸ k149_9
#print axioms close149
end AK3.Cost13.Batch
