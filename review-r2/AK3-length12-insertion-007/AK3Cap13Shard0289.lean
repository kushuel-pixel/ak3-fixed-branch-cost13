import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix289 : List Int := [-6,-1,-6,-6,1,1]
private def w289_0 : List Int := [-6,1,-6,-6,-1,-1,-6,-1,-6,-6,1,1]
private theorem k289_0 : ClosedSkeleton12 w289_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w289_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w289_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_0 28 (by decide +kernel))
private def w289_1 : List Int := [-1,-6,-1,6,-1,-1,-6,-1,-6,-6,1,1]
private theorem k289_1 : ClosedSkeleton12 w289_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_2 : List Int := [-6,-1,-1,-6,-6,-1,-6,-1,-6,-6,1,1]
private theorem k289_2 : ClosedSkeleton12 w289_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_3 : List Int := [6,6,-1,-1,6,-1,-6,-1,-6,-6,1,1]
private theorem k289_3 : ClosedSkeleton12 w289_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_4 : List Int := [-1,6,6,-1,6,-1,-6,-1,-6,-6,1,1]
private theorem k289_4 : ClosedSkeleton12 w289_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_5 : List Int := [-6,1,-6,-6,1,1,-6,-1,-6,-6,1,1]
private theorem k289_5 : ClosedSkeleton12 w289_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_6 : List Int := [-1,-6,-1,6,1,1,-6,-1,-6,-6,1,1]
private theorem k289_6 : ClosedSkeleton12 w289_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_7 : List Int := [-6,-1,-1,-6,-6,1,-6,-1,-6,-6,1,1]
private theorem k289_7 : ClosedSkeleton12 w289_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_8 : List Int := [6,6,-1,-1,6,1,-6,-1,-6,-6,1,1]
private theorem k289_8 : ClosedSkeleton12 w289_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w289_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w289_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w289_8 28 (by decide +kernel))
private def w289_9 : List Int := [-1,6,6,-1,6,1,-6,-1,-6,-6,1,1]
private theorem k289_9 : ClosedSkeleton12 w289_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_10 : List Int := [-6,-6,1,-6,-1,-6,-6,-1,-6,-6,1,1]
private theorem k289_10 : ClosedSkeleton12 w289_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_11 : List Int := [6,1,-6,1,1,-6,-6,-1,-6,-6,1,1]
private theorem k289_11 : ClosedSkeleton12 w289_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_12 : List Int := [1,1,-6,-1,-6,-6,-6,-1,-6,-6,1,1]
private theorem k289_12 : ClosedSkeleton12 w289_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w289_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_12 28 (by decide +kernel))
def bucket289 : List (List Int) := [w289_0,w289_1,w289_2,w289_3,w289_4,w289_5,w289_6,w289_7,w289_8,w289_9,w289_10,w289_11,w289_12]
private theorem cov289 : dfaShardWords suffix289 6 = bucket289 := by decide +kernel
theorem close289 (v : List Int) (hv : v ∈ dfaShardWords suffix289 6) : ClosedSkeleton12 v := by
  rw [cov289] at hv
  simp only [bucket289,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k289_0
  · exact hv.symm ▸ k289_1
  · exact hv.symm ▸ k289_2
  · exact hv.symm ▸ k289_3
  · exact hv.symm ▸ k289_4
  · exact hv.symm ▸ k289_5
  · exact hv.symm ▸ k289_6
  · exact hv.symm ▸ k289_7
  · exact hv.symm ▸ k289_8
  · exact hv.symm ▸ k289_9
  · exact hv.symm ▸ k289_10
  · exact hv.symm ▸ k289_11
  · exact hv.symm ▸ k289_12
#print axioms close289
end AK3.Cost13.Batch
