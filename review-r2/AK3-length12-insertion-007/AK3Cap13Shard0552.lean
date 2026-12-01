import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix552 : List Int := [-1,-6,1,6,-1,-6]
private def w552_0 : List Int := [-6,1,-6,-6,-6,-1,-1,-6,1,6,-1,-6]
private theorem k552_0 : ClosedSkeleton12 w552_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w552_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w552_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w552_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_0 28 (by decide +kernel))
private def w552_1 : List Int := [-6,1,6,6,6,-1,-1,-6,1,6,-1,-6]
private theorem k552_1 : ClosedSkeleton12 w552_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w552_2 : List Int := [-6,1,1,6,1,-6,-1,-6,1,6,-1,-6]
private theorem k552_2 : ClosedSkeleton12 w552_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w552_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w552_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_2 28 (by decide +kernel))
private def w552_3 : List Int := [6,-1,-6,1,-6,-6,-1,-6,1,6,-1,-6]
private theorem k552_3 : ClosedSkeleton12 w552_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w552_4 : List Int := [6,-1,6,1,-6,-6,-1,-6,1,6,-1,-6]
private theorem k552_4 : ClosedSkeleton12 w552_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w552_5 : List Int := [-6,-6,-1,-1,-1,6,-1,-6,1,6,-1,-6]
private theorem k552_5 : ClosedSkeleton12 w552_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w552_6 : List Int := [-6,-6,1,1,1,6,-1,-6,1,6,-1,-6]
private theorem k552_6 : ClosedSkeleton12 w552_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w552_7 : List Int := [6,1,1,-6,1,6,-1,-6,1,6,-1,-6]
private theorem k552_7 : ClosedSkeleton12 w552_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w552_8 : List Int := [6,1,1,6,1,6,-1,-6,1,6,-1,-6]
private theorem k552_8 : ClosedSkeleton12 w552_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w552_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w552_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w552_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w552_8 28 (by decide +kernel))
private def w552_9 : List Int := [-6,-1,6,1,6,6,-1,-6,1,6,-1,-6]
private theorem k552_9 : ClosedSkeleton12 w552_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket552 : List (List Int) := [w552_0,w552_1,w552_2,w552_3,w552_4,w552_5,w552_6,w552_7,w552_8,w552_9]
private theorem cov552 : dfaShardWords suffix552 6 = bucket552 := by decide +kernel
theorem close552 (v : List Int) (hv : v ∈ dfaShardWords suffix552 6) : ClosedSkeleton12 v := by
  rw [cov552] at hv
  simp only [bucket552,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k552_0
  · exact hv.symm ▸ k552_1
  · exact hv.symm ▸ k552_2
  · exact hv.symm ▸ k552_3
  · exact hv.symm ▸ k552_4
  · exact hv.symm ▸ k552_5
  · exact hv.symm ▸ k552_6
  · exact hv.symm ▸ k552_7
  · exact hv.symm ▸ k552_8
  · exact hv.symm ▸ k552_9
#print axioms close552
end AK3.Cost13.Batch
