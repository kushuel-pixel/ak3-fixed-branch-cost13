import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix69 : List Int := [-1,6,1,6,-1,-1]
private def w69_0 : List Int := [1,-6,-1,-6,-1,-1,-1,6,1,6,-1,-1]
private theorem k69_0 : ClosedSkeleton12 w69_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_1 : List Int := [1,-6,1,-6,-1,-1,-1,6,1,6,-1,-1]
private theorem k69_1 : ClosedSkeleton12 w69_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_2 : List Int := [-1,-6,-6,-1,6,-1,-1,6,1,6,-1,-1]
private theorem k69_2 : ClosedSkeleton12 w69_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_3 : List Int := [-6,1,-6,-1,-1,-6,-1,6,1,6,-1,-1]
private theorem k69_3 : ClosedSkeleton12 w69_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_4 : List Int := [6,6,1,-6,1,-6,-1,6,1,6,-1,-1]
private theorem k69_4 : ClosedSkeleton12 w69_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_5 : List Int := [1,6,1,-6,-6,-6,-1,6,1,6,-1,-1]
private theorem k69_5 : ClosedSkeleton12 w69_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_6 : List Int := [-6,-6,-1,-6,-1,6,-1,6,1,6,-1,-1]
private theorem k69_6 : ClosedSkeleton12 w69_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_7 : List Int := [-6,-6,-1,6,-1,6,-1,6,1,6,-1,-1]
private theorem k69_7 : ClosedSkeleton12 w69_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_8 : List Int := [6,-1,-6,1,1,6,-1,6,1,6,-1,-1]
private theorem k69_8 : ClosedSkeleton12 w69_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_9 : List Int := [6,-1,6,1,1,6,-1,6,1,6,-1,-1]
private theorem k69_9 : ClosedSkeleton12 w69_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_10 : List Int := [-1,-1,-1,6,1,6,-1,6,1,6,-1,-1]
private theorem k69_10 : ClosedSkeleton12 w69_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w69_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w69_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w69_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w69_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w69_10 28 (by decide +kernel))
private def w69_11 : List Int := [1,1,1,6,1,6,-1,6,1,6,-1,-1]
private theorem k69_11 : ClosedSkeleton12 w69_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_12 : List Int := [1,6,1,6,6,6,-1,6,1,6,-1,-1]
private theorem k69_12 : ClosedSkeleton12 w69_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w69_13 : List Int := [6,1,6,6,6,6,-1,6,1,6,-1,-1]
private theorem k69_13 : ClosedSkeleton12 w69_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket69 : List (List Int) := [w69_0,w69_1,w69_2,w69_3,w69_4,w69_5,w69_6,w69_7,w69_8,w69_9,w69_10,w69_11,w69_12,w69_13]
private theorem cov69 : dfaShardWords suffix69 6 = bucket69 := by decide +kernel
theorem close69 (v : List Int) (hv : v ∈ dfaShardWords suffix69 6) : ClosedSkeleton12 v := by
  rw [cov69] at hv
  simp only [bucket69,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k69_0
  · exact hv.symm ▸ k69_1
  · exact hv.symm ▸ k69_2
  · exact hv.symm ▸ k69_3
  · exact hv.symm ▸ k69_4
  · exact hv.symm ▸ k69_5
  · exact hv.symm ▸ k69_6
  · exact hv.symm ▸ k69_7
  · exact hv.symm ▸ k69_8
  · exact hv.symm ▸ k69_9
  · exact hv.symm ▸ k69_10
  · exact hv.symm ▸ k69_11
  · exact hv.symm ▸ k69_12
  · exact hv.symm ▸ k69_13
#print axioms close69
end AK3.Cost13.Batch
