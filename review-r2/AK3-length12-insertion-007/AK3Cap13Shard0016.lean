import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix16 : List Int := [1,-6,-6,-1,-1,-1]
private def w16_0 : List Int := [6,-1,-1,-1,6,1,1,-6,-6,-1,-1,-1]
private theorem k16_0 : ClosedSkeleton12 w16_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w16_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w16_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w16_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w16_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w16_0 28 (by decide +kernel))
private def w16_1 : List Int := [6,1,1,1,6,1,1,-6,-6,-1,-1,-1]
private theorem k16_1 : ClosedSkeleton12 w16_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w16_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w16_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w16_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w16_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w16_1 28 (by decide +kernel))
private def w16_2 : List Int := [-6,-1,-1,6,-1,-6,1,-6,-6,-1,-1,-1]
private theorem k16_2 : ClosedSkeleton12 w16_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_3 : List Int := [-6,-1,-1,6,1,-6,1,-6,-6,-1,-1,-1]
private theorem k16_3 : ClosedSkeleton12 w16_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_4 : List Int := [6,1,-6,-1,-6,-6,1,-6,-6,-1,-1,-1]
private theorem k16_4 : ClosedSkeleton12 w16_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_5 : List Int := [6,6,1,-6,-6,-6,1,-6,-6,-1,-1,-1]
private theorem k16_5 : ClosedSkeleton12 w16_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_6 : List Int := [6,-1,-1,-6,-1,6,1,-6,-6,-1,-1,-1]
private theorem k16_6 : ClosedSkeleton12 w16_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_7 : List Int := [-6,1,6,-1,6,6,1,-6,-6,-1,-1,-1]
private theorem k16_7 : ClosedSkeleton12 w16_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_8 : List Int := [-6,1,6,1,6,6,1,-6,-6,-1,-1,-1]
private theorem k16_8 : ClosedSkeleton12 w16_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_9 : List Int := [6,6,1,6,6,6,1,-6,-6,-1,-1,-1]
private theorem k16_9 : ClosedSkeleton12 w16_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket16 : List (List Int) := [w16_0,w16_1,w16_2,w16_3,w16_4,w16_5,w16_6,w16_7,w16_8,w16_9]
private theorem cov16 : dfaShardWords suffix16 6 = bucket16 := by decide +kernel
theorem close16 (v : List Int) (hv : v ∈ dfaShardWords suffix16 6) : ClosedSkeleton12 v := by
  rw [cov16] at hv
  simp only [bucket16,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k16_0
  · exact hv.symm ▸ k16_1
  · exact hv.symm ▸ k16_2
  · exact hv.symm ▸ k16_3
  · exact hv.symm ▸ k16_4
  · exact hv.symm ▸ k16_5
  · exact hv.symm ▸ k16_6
  · exact hv.symm ▸ k16_7
  · exact hv.symm ▸ k16_8
  · exact hv.symm ▸ k16_9
#print axioms close16
end AK3.Cost13.Batch
