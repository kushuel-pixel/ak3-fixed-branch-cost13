import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix493 : List Int := [1,6,-1,-1,-1,-6]
private def w493_0 : List Int := [-6,-1,-6,-6,1,1,1,6,-1,-1,-1,-6]
private theorem k493_0 : ClosedSkeleton12 w493_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_1 : List Int := [-1,6,6,1,6,1,1,6,-1,-1,-1,-6]
private theorem k493_1 : ClosedSkeleton12 w493_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_2 : List Int := [1,6,-1,-1,-1,-6,1,6,-1,-1,-1,-6]
private theorem k493_2 : ClosedSkeleton12 w493_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_3 : List Int := [-6,-6,1,6,-1,-6,1,6,-1,-1,-1,-6]
private theorem k493_3 : ClosedSkeleton12 w493_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_4 : List Int := [1,6,1,1,1,-6,1,6,-1,-1,-1,-6]
private theorem k493_4 : ClosedSkeleton12 w493_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_5 : List Int := [6,1,6,1,1,-6,1,6,-1,-1,-1,-6]
private theorem k493_5 : ClosedSkeleton12 w493_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w493_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w493_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w493_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w493_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w493_5 28 (by decide +kernel))
private def w493_6 : List Int := [-1,-1,-6,-1,-6,-6,1,6,-1,-1,-1,-6]
private theorem k493_6 : ClosedSkeleton12 w493_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_7 : List Int := [-1,-1,-6,1,-6,-6,1,6,-1,-1,-1,-6]
private theorem k493_7 : ClosedSkeleton12 w493_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_8 : List Int := [1,-6,-1,-1,-1,6,1,6,-1,-1,-1,-6]
private theorem k493_8 : ClosedSkeleton12 w493_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w493_9 : List Int := [1,-6,1,1,1,6,1,6,-1,-1,-1,-6]
private theorem k493_9 : ClosedSkeleton12 w493_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket493 : List (List Int) := [w493_0,w493_1,w493_2,w493_3,w493_4,w493_5,w493_6,w493_7,w493_8,w493_9]
private theorem cov493 : dfaShardWords suffix493 6 = bucket493 := by decide +kernel
theorem close493 (v : List Int) (hv : v ∈ dfaShardWords suffix493 6) : ClosedSkeleton12 v := by
  rw [cov493] at hv
  simp only [bucket493,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k493_0
  · exact hv.symm ▸ k493_1
  · exact hv.symm ▸ k493_2
  · exact hv.symm ▸ k493_3
  · exact hv.symm ▸ k493_4
  · exact hv.symm ▸ k493_5
  · exact hv.symm ▸ k493_6
  · exact hv.symm ▸ k493_7
  · exact hv.symm ▸ k493_8
  · exact hv.symm ▸ k493_9
#print axioms close493
end AK3.Cost13.Batch
