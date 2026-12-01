import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix267 : List Int := [-1,6,6,1,1,1]
private def w267_0 : List Int := [6,6,-1,-6,-1,-1,-1,6,6,1,1,1]
private theorem k267_0 : ClosedSkeleton12 w267_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_1 : List Int := [-1,-1,6,-1,-6,-1,-1,6,6,1,1,1]
private theorem k267_1 : ClosedSkeleton12 w267_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_2 : List Int := [1,6,-1,6,6,-1,-1,6,6,1,1,1]
private theorem k267_2 : ClosedSkeleton12 w267_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_3 : List Int := [-1,-6,-6,-1,-1,-6,-1,6,6,1,1,1]
private theorem k267_3 : ClosedSkeleton12 w267_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w267_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w267_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w267_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w267_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w267_3 28 (by decide +kernel))
private def w267_4 : List Int := [-6,1,1,-6,1,-6,-1,6,6,1,1,1]
private theorem k267_4 : ClosedSkeleton12 w267_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_5 : List Int := [1,1,-6,-6,1,-6,-1,6,6,1,1,1]
private theorem k267_5 : ClosedSkeleton12 w267_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_6 : List Int := [-1,6,-1,-1,-6,-6,-1,6,6,1,1,1]
private theorem k267_6 : ClosedSkeleton12 w267_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w267_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w267_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w267_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w267_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w267_6 28 (by decide +kernel))
private def w267_7 : List Int := [-6,-1,-6,1,-6,-6,-1,6,6,1,1,1]
private theorem k267_7 : ClosedSkeleton12 w267_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_8 : List Int := [-1,-6,-6,-1,-1,6,-1,6,6,1,1,1]
private theorem k267_8 : ClosedSkeleton12 w267_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_9 : List Int := [-6,1,1,-6,1,6,-1,6,6,1,1,1]
private theorem k267_9 : ClosedSkeleton12 w267_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_10 : List Int := [1,1,-6,-6,1,6,-1,6,6,1,1,1]
private theorem k267_10 : ClosedSkeleton12 w267_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_11 : List Int := [-1,6,-1,-1,6,6,-1,6,6,1,1,1]
private theorem k267_11 : ClosedSkeleton12 w267_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_12 : List Int := [-6,-1,-6,1,6,6,-1,6,6,1,1,1]
private theorem k267_12 : ClosedSkeleton12 w267_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket267 : List (List Int) := [w267_0,w267_1,w267_2,w267_3,w267_4,w267_5,w267_6,w267_7,w267_8,w267_9,w267_10,w267_11,w267_12]
private theorem cov267 : dfaShardWords suffix267 6 = bucket267 := by decide +kernel
theorem close267 (v : List Int) (hv : v ∈ dfaShardWords suffix267 6) : ClosedSkeleton12 v := by
  rw [cov267] at hv
  simp only [bucket267,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k267_0
  · exact hv.symm ▸ k267_1
  · exact hv.symm ▸ k267_2
  · exact hv.symm ▸ k267_3
  · exact hv.symm ▸ k267_4
  · exact hv.symm ▸ k267_5
  · exact hv.symm ▸ k267_6
  · exact hv.symm ▸ k267_7
  · exact hv.symm ▸ k267_8
  · exact hv.symm ▸ k267_9
  · exact hv.symm ▸ k267_10
  · exact hv.symm ▸ k267_11
  · exact hv.symm ▸ k267_12
#print axioms close267
end AK3.Cost13.Batch
