import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix292 : List Int := [-6,1,-6,-6,1,1]
private def w292_0 : List Int := [1,-6,-1,6,-1,-1,-6,1,-6,-6,1,1]
private theorem k292_0 : ClosedSkeleton12 w292_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w292_1 : List Int := [1,-6,1,6,-1,-1,-6,1,-6,-6,1,1]
private theorem k292_1 : ClosedSkeleton12 w292_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w292_2 : List Int := [-1,6,6,1,6,-1,-6,1,-6,-6,1,1]
private theorem k292_2 : ClosedSkeleton12 w292_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w292_3 : List Int := [-1,-6,1,6,1,1,-6,1,-6,-6,1,1]
private theorem k292_3 : ClosedSkeleton12 w292_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w292_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w292_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w292_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_3 28 (by decide +kernel))
private def w292_4 : List Int := [-1,-1,-6,-6,-6,1,-6,1,-6,-6,1,1]
private theorem k292_4 : ClosedSkeleton12 w292_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w292_5 : List Int := [1,6,6,-1,6,1,-6,1,-6,-6,1,1]
private theorem k292_5 : ClosedSkeleton12 w292_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w292_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w292_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w292_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_5 28 (by decide +kernel))
private def w292_6 : List Int := [1,6,6,1,6,1,-6,1,-6,-6,1,1]
private theorem k292_6 : ClosedSkeleton12 w292_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w292_7 : List Int := [-1,-1,6,6,6,1,-6,1,-6,-6,1,1]
private theorem k292_7 : ClosedSkeleton12 w292_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w292_8 : List Int := [-1,6,-1,-1,-1,-6,-6,1,-6,-6,1,1]
private theorem k292_8 : ClosedSkeleton12 w292_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w292_8 28 (by decide +kernel))
private def w292_9 : List Int := [-1,6,1,1,1,-6,-6,1,-6,-6,1,1]
private theorem k292_9 : ClosedSkeleton12 w292_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket292 : List (List Int) := [w292_0,w292_1,w292_2,w292_3,w292_4,w292_5,w292_6,w292_7,w292_8,w292_9]
private theorem cov292 : dfaShardWords suffix292 6 = bucket292 := by decide +kernel
theorem close292 (v : List Int) (hv : v ∈ dfaShardWords suffix292 6) : ClosedSkeleton12 v := by
  rw [cov292] at hv
  simp only [bucket292,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k292_0
  · exact hv.symm ▸ k292_1
  · exact hv.symm ▸ k292_2
  · exact hv.symm ▸ k292_3
  · exact hv.symm ▸ k292_4
  · exact hv.symm ▸ k292_5
  · exact hv.symm ▸ k292_6
  · exact hv.symm ▸ k292_7
  · exact hv.symm ▸ k292_8
  · exact hv.symm ▸ k292_9
#print axioms close292
end AK3.Cost13.Batch
