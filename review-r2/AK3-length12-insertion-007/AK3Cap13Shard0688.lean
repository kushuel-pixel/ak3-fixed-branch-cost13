import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix688 : List Int := [-6,1,-6,1,-6,-6]
private def w688_0 : List Int := [6,-1,-6,-1,-6,-1,-6,1,-6,1,-6,-6]
private theorem k688_0 : ClosedSkeleton12 w688_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_1 : List Int := [6,-1,6,-1,-6,-1,-6,1,-6,1,-6,-6]
private theorem k688_1 : ClosedSkeleton12 w688_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_2 : List Int := [1,6,-1,-1,6,-1,-6,1,-6,1,-6,-6]
private theorem k688_2 : ClosedSkeleton12 w688_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w688_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w688_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w688_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w688_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w688_2 28 (by decide +kernel))
private def w688_3 : List Int := [-6,-6,1,6,6,-1,-6,1,-6,1,-6,-6]
private theorem k688_3 : ClosedSkeleton12 w688_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_4 : List Int := [6,-1,-1,-6,1,1,-6,1,-6,1,-6,-6]
private theorem k688_4 : ClosedSkeleton12 w688_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_5 : List Int := [-6,-1,-6,-1,-6,1,-6,1,-6,1,-6,-6]
private theorem k688_5 : ClosedSkeleton12 w688_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_6 : List Int := [-1,6,1,1,-6,1,-6,1,-6,1,-6,-6]
private theorem k688_6 : ClosedSkeleton12 w688_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_7 : List Int := [1,6,1,1,6,1,-6,1,-6,1,-6,-6]
private theorem k688_7 : ClosedSkeleton12 w688_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w688_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w688_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w688_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w688_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w688_7 28 (by decide +kernel))
private def w688_8 : List Int := [6,1,6,1,6,1,-6,1,-6,1,-6,-6]
private theorem k688_8 : ClosedSkeleton12 w688_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_9 : List Int := [-6,1,1,1,1,-6,-6,1,-6,1,-6,-6]
private theorem k688_9 : ClosedSkeleton12 w688_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w688_10 : List Int := [1,1,-6,1,1,-6,-6,1,-6,1,-6,-6]
private theorem k688_10 : ClosedSkeleton12 w688_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket688 : List (List Int) := [w688_0,w688_1,w688_2,w688_3,w688_4,w688_5,w688_6,w688_7,w688_8,w688_9,w688_10]
private theorem cov688 : dfaShardWords suffix688 6 = bucket688 := by decide +kernel
theorem close688 (v : List Int) (hv : v ∈ dfaShardWords suffix688 6) : ClosedSkeleton12 v := by
  rw [cov688] at hv
  simp only [bucket688,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k688_0
  · exact hv.symm ▸ k688_1
  · exact hv.symm ▸ k688_2
  · exact hv.symm ▸ k688_3
  · exact hv.symm ▸ k688_4
  · exact hv.symm ▸ k688_5
  · exact hv.symm ▸ k688_6
  · exact hv.symm ▸ k688_7
  · exact hv.symm ▸ k688_8
  · exact hv.symm ▸ k688_9
  · exact hv.symm ▸ k688_10
#print axioms close688
end AK3.Cost13.Batch
