import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix263 : List Int := [6,-1,6,1,1,1]
private def w263_0 : List Int := [6,1,1,-6,-1,-1,6,-1,6,1,1,1]
private theorem k263_0 : ClosedSkeleton12 w263_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_1 : List Int := [6,1,1,6,-1,-1,6,-1,6,1,1,1]
private theorem k263_1 : ClosedSkeleton12 w263_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_2 : List Int := [1,6,-1,-1,-6,-1,6,-1,6,1,1,1]
private theorem k263_2 : ClosedSkeleton12 w263_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_3 : List Int := [-6,1,-6,1,6,-1,6,-1,6,1,1,1]
private theorem k263_3 : ClosedSkeleton12 w263_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_4 : List Int := [-6,-6,-1,-6,-6,1,6,-1,6,1,1,1]
private theorem k263_4 : ClosedSkeleton12 w263_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_5 : List Int := [-6,-6,-1,6,6,1,6,-1,6,1,1,1]
private theorem k263_5 : ClosedSkeleton12 w263_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_6 : List Int := [1,-6,-1,6,-1,6,6,-1,6,1,1,1]
private theorem k263_6 : ClosedSkeleton12 w263_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w263_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w263_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w263_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w263_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w263_6 28 (by decide +kernel))
private def w263_7 : List Int := [1,-6,1,6,-1,6,6,-1,6,1,1,1]
private theorem k263_7 : ClosedSkeleton12 w263_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w263_8 : List Int := [-6,-1,-6,-6,1,6,6,-1,6,1,1,1]
private theorem k263_8 : ClosedSkeleton12 w263_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w263_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w263_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w263_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w263_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w263_8 28 (by decide +kernel))
private def w263_9 : List Int := [-1,6,6,1,6,6,6,-1,6,1,1,1]
private theorem k263_9 : ClosedSkeleton12 w263_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket263 : List (List Int) := [w263_0,w263_1,w263_2,w263_3,w263_4,w263_5,w263_6,w263_7,w263_8,w263_9]
private theorem cov263 : dfaShardWords suffix263 6 = bucket263 := by decide +kernel
theorem close263 (v : List Int) (hv : v ∈ dfaShardWords suffix263 6) : ClosedSkeleton12 v := by
  rw [cov263] at hv
  simp only [bucket263,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k263_0
  · exact hv.symm ▸ k263_1
  · exact hv.symm ▸ k263_2
  · exact hv.symm ▸ k263_3
  · exact hv.symm ▸ k263_4
  · exact hv.symm ▸ k263_5
  · exact hv.symm ▸ k263_6
  · exact hv.symm ▸ k263_7
  · exact hv.symm ▸ k263_8
  · exact hv.symm ▸ k263_9
#print axioms close263
end AK3.Cost13.Batch
