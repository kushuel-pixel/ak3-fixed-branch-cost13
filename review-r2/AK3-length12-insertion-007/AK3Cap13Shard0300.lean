import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix300 : List Int := [-1,-6,-1,6,1,1]
private def w300_0 : List Int := [-6,1,-6,-6,-1,-1,-1,-6,-1,6,1,1]
private theorem k300_0 : ClosedSkeleton12 w300_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w300_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w300_0 28 (by decide +kernel))
private def w300_1 : List Int := [-1,-6,-1,6,-1,-1,-1,-6,-1,6,1,1]
private theorem k300_1 : ClosedSkeleton12 w300_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_2 : List Int := [-6,-1,-1,-6,-6,-1,-1,-6,-1,6,1,1]
private theorem k300_2 : ClosedSkeleton12 w300_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_3 : List Int := [6,6,-1,-1,6,-1,-1,-6,-1,6,1,1]
private theorem k300_3 : ClosedSkeleton12 w300_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_4 : List Int := [-1,6,6,-1,6,-1,-1,-6,-1,6,1,1]
private theorem k300_4 : ClosedSkeleton12 w300_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_5 : List Int := [-6,-6,1,-6,-1,-6,-1,-6,-1,6,1,1]
private theorem k300_5 : ClosedSkeleton12 w300_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_6 : List Int := [6,1,-6,1,1,-6,-1,-6,-1,6,1,1]
private theorem k300_6 : ClosedSkeleton12 w300_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w300_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_6 28 (by decide +kernel))
private def w300_7 : List Int := [1,1,-6,-1,-6,-6,-1,-6,-1,6,1,1]
private theorem k300_7 : ClosedSkeleton12 w300_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w300_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w300_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w300_7 28 (by decide +kernel))
private def w300_8 : List Int := [-1,-1,-1,-6,1,6,-1,-6,-1,6,1,1]
private theorem k300_8 : ClosedSkeleton12 w300_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_9 : List Int := [1,1,1,-6,1,6,-1,-6,-1,6,1,1]
private theorem k300_9 : ClosedSkeleton12 w300_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w300_10 : List Int := [-6,1,6,6,6,6,-1,-6,-1,6,1,1]
private theorem k300_10 : ClosedSkeleton12 w300_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket300 : List (List Int) := [w300_0,w300_1,w300_2,w300_3,w300_4,w300_5,w300_6,w300_7,w300_8,w300_9,w300_10]
private theorem cov300 : dfaShardWords suffix300 6 = bucket300 := by decide +kernel
theorem close300 (v : List Int) (hv : v ∈ dfaShardWords suffix300 6) : ClosedSkeleton12 v := by
  rw [cov300] at hv
  simp only [bucket300,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k300_0
  · exact hv.symm ▸ k300_1
  · exact hv.symm ▸ k300_2
  · exact hv.symm ▸ k300_3
  · exact hv.symm ▸ k300_4
  · exact hv.symm ▸ k300_5
  · exact hv.symm ▸ k300_6
  · exact hv.symm ▸ k300_7
  · exact hv.symm ▸ k300_8
  · exact hv.symm ▸ k300_9
  · exact hv.symm ▸ k300_10
#print axioms close300
end AK3.Cost13.Batch
