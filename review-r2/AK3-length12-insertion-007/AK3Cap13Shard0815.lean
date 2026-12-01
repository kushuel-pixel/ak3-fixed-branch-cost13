import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix815 : List Int := [-6,-6,1,1,1,6]
private def w815_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,-6,1,1,1,6]
private theorem k815_0 : ClosedSkeleton12 w815_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_1 : List Int := [-1,6,-1,-1,-6,-1,-6,-6,1,1,1,6]
private theorem k815_1 : ClosedSkeleton12 w815_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_2 : List Int := [-6,-1,-6,1,-6,-1,-6,-6,1,1,1,6]
private theorem k815_2 : ClosedSkeleton12 w815_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_3 : List Int := [-1,6,-1,-1,6,-1,-6,-6,1,1,1,6]
private theorem k815_3 : ClosedSkeleton12 w815_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w815_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w815_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_3 28 (by decide +kernel))
private def w815_4 : List Int := [-6,-1,-6,1,6,-1,-6,-6,1,1,1,6]
private theorem k815_4 : ClosedSkeleton12 w815_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_5 : List Int := [-1,-6,-6,1,1,1,-6,-6,1,1,1,6]
private theorem k815_5 : ClosedSkeleton12 w815_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_6 : List Int := [1,6,1,1,-6,1,-6,-6,1,1,1,6]
private theorem k815_6 : ClosedSkeleton12 w815_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w815_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_6 28 (by decide +kernel))
private def w815_7 : List Int := [6,1,6,1,-6,1,-6,-6,1,1,1,6]
private theorem k815_7 : ClosedSkeleton12 w815_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_8 : List Int := [-6,1,-6,-1,6,1,-6,-6,1,1,1,6]
private theorem k815_8 : ClosedSkeleton12 w815_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w815_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w815_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w815_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w815_8 28 (by decide +kernel))
private def w815_9 : List Int := [6,1,-6,1,6,1,-6,-6,1,1,1,6]
private theorem k815_9 : ClosedSkeleton12 w815_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,-6,1,1,1,6]
private theorem k815_10 : ClosedSkeleton12 w815_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w815_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,-6,1,1,1,6]
private theorem k815_11 : ClosedSkeleton12 w815_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket815 : List (List Int) := [w815_0,w815_1,w815_2,w815_3,w815_4,w815_5,w815_6,w815_7,w815_8,w815_9,w815_10,w815_11]
private theorem cov815 : dfaShardWords suffix815 6 = bucket815 := by decide +kernel
theorem close815 (v : List Int) (hv : v ∈ dfaShardWords suffix815 6) : ClosedSkeleton12 v := by
  rw [cov815] at hv
  simp only [bucket815,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k815_0
  · exact hv.symm ▸ k815_1
  · exact hv.symm ▸ k815_2
  · exact hv.symm ▸ k815_3
  · exact hv.symm ▸ k815_4
  · exact hv.symm ▸ k815_5
  · exact hv.symm ▸ k815_6
  · exact hv.symm ▸ k815_7
  · exact hv.symm ▸ k815_8
  · exact hv.symm ▸ k815_9
  · exact hv.symm ▸ k815_10
  · exact hv.symm ▸ k815_11
#print axioms close815
end AK3.Cost13.Batch
