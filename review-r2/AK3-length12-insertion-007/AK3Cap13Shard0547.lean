import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix547 : List Int := [1,6,-1,6,-1,-6]
private def w547_0 : List Int := [6,1,-6,1,1,1,1,6,-1,6,-1,-6]
private theorem k547_0 : ClosedSkeleton12 w547_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_1 : List Int := [1,1,-6,-1,-6,1,1,6,-1,6,-1,-6]
private theorem k547_1 : ClosedSkeleton12 w547_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w547_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w547_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w547_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w547_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w547_1 28 (by decide +kernel))
private def w547_2 : List Int := [-1,-6,-1,6,6,1,1,6,-1,6,-1,-6]
private theorem k547_2 : ClosedSkeleton12 w547_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w547_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w547_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w547_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w547_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w547_2 28 (by decide +kernel))
private def w547_3 : List Int := [6,1,1,-6,-1,-6,1,6,-1,6,-1,-6]
private theorem k547_3 : ClosedSkeleton12 w547_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_4 : List Int := [6,1,1,6,-1,-6,1,6,-1,6,-1,-6]
private theorem k547_4 : ClosedSkeleton12 w547_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_5 : List Int := [6,6,6,6,1,-6,1,6,-1,6,-1,-6]
private theorem k547_5 : ClosedSkeleton12 w547_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_6 : List Int := [1,6,-1,-1,-6,-6,1,6,-1,6,-1,-6]
private theorem k547_6 : ClosedSkeleton12 w547_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_7 : List Int := [1,-6,-6,-1,-1,6,1,6,-1,6,-1,-6]
private theorem k547_7 : ClosedSkeleton12 w547_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_8 : List Int := [-1,-1,-6,-6,1,6,1,6,-1,6,-1,-6]
private theorem k547_8 : ClosedSkeleton12 w547_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_9 : List Int := [6,-1,-6,-1,6,6,1,6,-1,6,-1,-6]
private theorem k547_9 : ClosedSkeleton12 w547_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w547_10 : List Int := [6,-1,6,-1,6,6,1,6,-1,6,-1,-6]
private theorem k547_10 : ClosedSkeleton12 w547_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket547 : List (List Int) := [w547_0,w547_1,w547_2,w547_3,w547_4,w547_5,w547_6,w547_7,w547_8,w547_9,w547_10]
private theorem cov547 : dfaShardWords suffix547 6 = bucket547 := by decide +kernel
theorem close547 (v : List Int) (hv : v ∈ dfaShardWords suffix547 6) : ClosedSkeleton12 v := by
  rw [cov547] at hv
  simp only [bucket547,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k547_0
  · exact hv.symm ▸ k547_1
  · exact hv.symm ▸ k547_2
  · exact hv.symm ▸ k547_3
  · exact hv.symm ▸ k547_4
  · exact hv.symm ▸ k547_5
  · exact hv.symm ▸ k547_6
  · exact hv.symm ▸ k547_7
  · exact hv.symm ▸ k547_8
  · exact hv.symm ▸ k547_9
  · exact hv.symm ▸ k547_10
#print axioms close547
end AK3.Cost13.Batch
