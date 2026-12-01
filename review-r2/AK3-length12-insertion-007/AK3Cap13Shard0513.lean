import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix513 : List Int := [-1,-1,-1,-6,-1,-6]
private def w513_0 : List Int := [-6,-1,6,6,-1,-1,-1,-1,-1,-6,-1,-6]
private theorem k513_0 : ClosedSkeleton12 w513_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w513_1 : List Int := [1,-6,-6,-1,-6,-1,-1,-1,-1,-6,-1,-6]
private theorem k513_1 : ClosedSkeleton12 w513_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w513_2 : List Int := [-6,-1,-6,-1,-1,-6,-1,-1,-1,-6,-1,-6]
private theorem k513_2 : ClosedSkeleton12 w513_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w513_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w513_2 28 (by decide +kernel))
private def w513_3 : List Int := [6,6,-1,-6,1,-6,-1,-1,-1,-6,-1,-6]
private theorem k513_3 : ClosedSkeleton12 w513_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w513_4 : List Int := [1,1,6,1,-6,-6,-1,-1,-1,-6,-1,-6]
private theorem k513_4 : ClosedSkeleton12 w513_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w513_5 : List Int := [-1,6,1,-6,-6,-6,-1,-1,-1,-6,-1,-6]
private theorem k513_5 : ClosedSkeleton12 w513_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w513_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w513_5 28 (by decide +kernel))
private def w513_6 : List Int := [-6,-1,-6,-1,-1,6,-1,-1,-1,-6,-1,-6]
private theorem k513_6 : ClosedSkeleton12 w513_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w513_7 : List Int := [6,6,-1,-6,1,6,-1,-1,-1,-6,-1,-6]
private theorem k513_7 : ClosedSkeleton12 w513_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w513_8 : List Int := [1,1,6,1,6,6,-1,-1,-1,-6,-1,-6]
private theorem k513_8 : ClosedSkeleton12 w513_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w513_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w513_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_8 28 (by decide +kernel))
private def w513_9 : List Int := [-1,6,1,6,6,6,-1,-1,-1,-6,-1,-6]
private theorem k513_9 : ClosedSkeleton12 w513_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket513 : List (List Int) := [w513_0,w513_1,w513_2,w513_3,w513_4,w513_5,w513_6,w513_7,w513_8,w513_9]
private theorem cov513 : dfaShardWords suffix513 6 = bucket513 := by decide +kernel
theorem close513 (v : List Int) (hv : v ∈ dfaShardWords suffix513 6) : ClosedSkeleton12 v := by
  rw [cov513] at hv
  simp only [bucket513,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k513_0
  · exact hv.symm ▸ k513_1
  · exact hv.symm ▸ k513_2
  · exact hv.symm ▸ k513_3
  · exact hv.symm ▸ k513_4
  · exact hv.symm ▸ k513_5
  · exact hv.symm ▸ k513_6
  · exact hv.symm ▸ k513_7
  · exact hv.symm ▸ k513_8
  · exact hv.symm ▸ k513_9
#print axioms close513
end AK3.Cost13.Batch
