import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix104 : List Int := [6,1,6,-1,-6,-1]
private def w104_0 : List Int := [-6,1,6,-1,-1,-1,6,1,6,-1,-6,-1]
private theorem k104_0 : ClosedSkeleton12 w104_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_1 : List Int := [6,6,1,6,-1,-1,6,1,6,-1,-6,-1]
private theorem k104_1 : ClosedSkeleton12 w104_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_2 : List Int := [-1,-6,-1,-6,-6,-1,6,1,6,-1,-6,-1]
private theorem k104_2 : ClosedSkeleton12 w104_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_3 : List Int := [1,1,-6,-1,6,-1,6,1,6,-1,-6,-1]
private theorem k104_3 : ClosedSkeleton12 w104_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_4 : List Int := [-6,1,6,1,1,1,6,1,6,-1,-6,-1]
private theorem k104_4 : ClosedSkeleton12 w104_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w104_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w104_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w104_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w104_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w104_4 28 (by decide +kernel))
private def w104_5 : List Int := [6,6,1,6,1,1,6,1,6,-1,-6,-1]
private theorem k104_5 : ClosedSkeleton12 w104_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_6 : List Int := [-1,-6,-1,-6,-6,1,6,1,6,-1,-6,-1]
private theorem k104_6 : ClosedSkeleton12 w104_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w104_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w104_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w104_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w104_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w104_6 28 (by decide +kernel))
private def w104_7 : List Int := [1,1,-6,-1,6,1,6,1,6,-1,-6,-1]
private theorem k104_7 : ClosedSkeleton12 w104_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_8 : List Int := [1,1,6,6,-1,6,6,1,6,-1,-6,-1]
private theorem k104_8 : ClosedSkeleton12 w104_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_9 : List Int := [-1,6,6,1,1,6,6,1,6,-1,-6,-1]
private theorem k104_9 : ClosedSkeleton12 w104_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_10 : List Int := [-6,-6,-6,-6,1,6,6,1,6,-1,-6,-1]
private theorem k104_10 : ClosedSkeleton12 w104_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_11 : List Int := [6,1,-6,-1,6,6,6,1,6,-1,-6,-1]
private theorem k104_11 : ClosedSkeleton12 w104_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket104 : List (List Int) := [w104_0,w104_1,w104_2,w104_3,w104_4,w104_5,w104_6,w104_7,w104_8,w104_9,w104_10,w104_11]
private theorem cov104 : dfaShardWords suffix104 6 = bucket104 := by decide +kernel
theorem close104 (v : List Int) (hv : v ∈ dfaShardWords suffix104 6) : ClosedSkeleton12 v := by
  rw [cov104] at hv
  simp only [bucket104,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k104_0
  · exact hv.symm ▸ k104_1
  · exact hv.symm ▸ k104_2
  · exact hv.symm ▸ k104_3
  · exact hv.symm ▸ k104_4
  · exact hv.symm ▸ k104_5
  · exact hv.symm ▸ k104_6
  · exact hv.symm ▸ k104_7
  · exact hv.symm ▸ k104_8
  · exact hv.symm ▸ k104_9
  · exact hv.symm ▸ k104_10
  · exact hv.symm ▸ k104_11
#print axioms close104
end AK3.Cost13.Batch
