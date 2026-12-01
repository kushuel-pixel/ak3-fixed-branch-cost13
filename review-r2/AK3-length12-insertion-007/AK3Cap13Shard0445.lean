import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix445 : List Int := [-6,1,-6,1,6,1]
private def w445_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,1,-6,1,6,1]
private theorem k445_0 : ClosedSkeleton12 w445_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w445_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w445_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w445_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w445_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w445_0 28 (by decide +kernel))
private def w445_1 : List Int := [-6,-6,-1,6,-1,-1,-6,1,-6,1,6,1]
private theorem k445_1 : ClosedSkeleton12 w445_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_2 : List Int := [-1,-1,6,1,-6,-1,-6,1,-6,1,6,1]
private theorem k445_2 : ClosedSkeleton12 w445_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_3 : List Int := [6,1,-6,-6,-6,-1,-6,1,-6,1,6,1]
private theorem k445_3 : ClosedSkeleton12 w445_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w445_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w445_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w445_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w445_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w445_3 28 (by decide +kernel))
private def w445_4 : List Int := [1,6,1,6,6,-1,-6,1,-6,1,6,1]
private theorem k445_4 : ClosedSkeleton12 w445_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_5 : List Int := [6,1,6,6,6,-1,-6,1,-6,1,6,1]
private theorem k445_5 : ClosedSkeleton12 w445_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_6 : List Int := [6,-1,-6,-6,-6,1,-6,1,-6,1,6,1]
private theorem k445_6 : ClosedSkeleton12 w445_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_7 : List Int := [6,-1,6,6,6,1,-6,1,-6,1,6,1]
private theorem k445_7 : ClosedSkeleton12 w445_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_8 : List Int := [6,6,-1,-1,-1,-6,-6,1,-6,1,6,1]
private theorem k445_8 : ClosedSkeleton12 w445_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_9 : List Int := [-1,6,6,-1,-1,-6,-6,1,-6,1,6,1]
private theorem k445_9 : ClosedSkeleton12 w445_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_10 : List Int := [6,6,1,1,1,-6,-6,1,-6,1,6,1]
private theorem k445_10 : ClosedSkeleton12 w445_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_11 : List Int := [1,1,6,6,1,-6,-6,1,-6,1,6,1]
private theorem k445_11 : ClosedSkeleton12 w445_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_12 : List Int := [-6,-1,6,1,-6,-6,-6,1,-6,1,6,1]
private theorem k445_12 : ClosedSkeleton12 w445_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket445 : List (List Int) := [w445_0,w445_1,w445_2,w445_3,w445_4,w445_5,w445_6,w445_7,w445_8,w445_9,w445_10,w445_11,w445_12]
private theorem cov445 : dfaShardWords suffix445 6 = bucket445 := by decide +kernel
theorem close445 (v : List Int) (hv : v ∈ dfaShardWords suffix445 6) : ClosedSkeleton12 v := by
  rw [cov445] at hv
  simp only [bucket445,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k445_0
  · exact hv.symm ▸ k445_1
  · exact hv.symm ▸ k445_2
  · exact hv.symm ▸ k445_3
  · exact hv.symm ▸ k445_4
  · exact hv.symm ▸ k445_5
  · exact hv.symm ▸ k445_6
  · exact hv.symm ▸ k445_7
  · exact hv.symm ▸ k445_8
  · exact hv.symm ▸ k445_9
  · exact hv.symm ▸ k445_10
  · exact hv.symm ▸ k445_11
  · exact hv.symm ▸ k445_12
#print axioms close445
end AK3.Cost13.Batch
