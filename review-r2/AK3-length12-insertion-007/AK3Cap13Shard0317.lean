import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix317 : List Int := [6,-1,6,6,1,1]
private def w317_0 : List Int := [-1,-6,-1,-6,-1,-1,6,-1,6,6,1,1]
private theorem k317_0 : ClosedSkeleton12 w317_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w317_1 : List Int := [-6,1,6,6,-1,-1,6,-1,6,6,1,1]
private theorem k317_1 : ClosedSkeleton12 w317_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w317_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w317_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w317_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w317_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w317_1 28 (by decide +kernel))
private def w317_2 : List Int := [-1,-6,-6,-1,-6,-1,6,-1,6,6,1,1]
private theorem k317_2 : ClosedSkeleton12 w317_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w317_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w317_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w317_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w317_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w317_2 28 (by decide +kernel))
private def w317_3 : List Int := [1,-6,-6,-1,6,-1,6,-1,6,6,1,1]
private theorem k317_3 : ClosedSkeleton12 w317_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w317_4 : List Int := [-1,6,-1,-6,1,1,6,-1,6,6,1,1]
private theorem k317_4 : ClosedSkeleton12 w317_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w317_5 : List Int := [1,6,-1,6,1,1,6,-1,6,6,1,1]
private theorem k317_5 : ClosedSkeleton12 w317_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w317_6 : List Int := [6,6,-1,-1,-6,1,6,-1,6,6,1,1]
private theorem k317_6 : ClosedSkeleton12 w317_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w317_7 : List Int := [-1,6,6,-1,-6,1,6,-1,6,6,1,1]
private theorem k317_7 : ClosedSkeleton12 w317_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w317_8 : List Int := [-6,-1,-1,6,6,1,6,-1,6,6,1,1]
private theorem k317_8 : ClosedSkeleton12 w317_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket317 : List (List Int) := [w317_0,w317_1,w317_2,w317_3,w317_4,w317_5,w317_6,w317_7,w317_8]
private theorem cov317 : dfaShardWords suffix317 6 = bucket317 := by decide +kernel
theorem close317 (v : List Int) (hv : v ∈ dfaShardWords suffix317 6) : ClosedSkeleton12 v := by
  rw [cov317] at hv
  simp only [bucket317,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k317_0
  · exact hv.symm ▸ k317_1
  · exact hv.symm ▸ k317_2
  · exact hv.symm ▸ k317_3
  · exact hv.symm ▸ k317_4
  · exact hv.symm ▸ k317_5
  · exact hv.symm ▸ k317_6
  · exact hv.symm ▸ k317_7
  · exact hv.symm ▸ k317_8
#print axioms close317
end AK3.Cost13.Batch
