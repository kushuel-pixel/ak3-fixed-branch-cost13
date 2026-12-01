import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix427 : List Int := [-6,1,6,-1,6,1]
private def w427_0 : List Int := [-6,-6,1,-6,-1,-1,-6,1,6,-1,6,1]
private theorem k427_0 : ClosedSkeleton12 w427_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_0 28 (by decide +kernel))
private def w427_1 : List Int := [1,1,-6,-1,-6,-1,-6,1,6,-1,6,1]
private theorem k427_1 : ClosedSkeleton12 w427_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w427_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_1 28 (by decide +kernel))
private def w427_2 : List Int := [-1,-6,-1,6,6,-1,-6,1,6,-1,6,1]
private theorem k427_2 : ClosedSkeleton12 w427_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w427_3 : List Int := [6,6,1,-6,1,1,-6,1,6,-1,6,1]
private theorem k427_3 : ClosedSkeleton12 w427_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_3 28 (by decide +kernel))
private def w427_4 : List Int := [1,6,1,-6,-6,1,-6,1,6,-1,6,1]
private theorem k427_4 : ClosedSkeleton12 w427_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w427_5 : List Int := [-1,-1,6,1,6,1,-6,1,6,-1,6,1]
private theorem k427_5 : ClosedSkeleton12 w427_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w427_6 : List Int := [-6,1,1,-6,-1,-6,-6,1,6,-1,6,1]
private theorem k427_6 : ClosedSkeleton12 w427_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w427_7 : List Int := [1,1,-6,-6,-1,-6,-6,1,6,-1,6,1]
private theorem k427_7 : ClosedSkeleton12 w427_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w427_8 : List Int := [-1,-6,-6,1,1,-6,-6,1,6,-1,6,1]
private theorem k427_8 : ClosedSkeleton12 w427_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w427_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w427_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w427_8 28 (by decide +kernel))
private def w427_9 : List Int := [1,6,1,1,-6,-6,-6,1,6,-1,6,1]
private theorem k427_9 : ClosedSkeleton12 w427_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w427_10 : List Int := [6,1,6,1,-6,-6,-6,1,6,-1,6,1]
private theorem k427_10 : ClosedSkeleton12 w427_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket427 : List (List Int) := [w427_0,w427_1,w427_2,w427_3,w427_4,w427_5,w427_6,w427_7,w427_8,w427_9,w427_10]
private theorem cov427 : dfaShardWords suffix427 6 = bucket427 := by decide +kernel
theorem close427 (v : List Int) (hv : v ∈ dfaShardWords suffix427 6) : ClosedSkeleton12 v := by
  rw [cov427] at hv
  simp only [bucket427,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k427_0
  · exact hv.symm ▸ k427_1
  · exact hv.symm ▸ k427_2
  · exact hv.symm ▸ k427_3
  · exact hv.symm ▸ k427_4
  · exact hv.symm ▸ k427_5
  · exact hv.symm ▸ k427_6
  · exact hv.symm ▸ k427_7
  · exact hv.symm ▸ k427_8
  · exact hv.symm ▸ k427_9
  · exact hv.symm ▸ k427_10
#print axioms close427
end AK3.Cost13.Batch
