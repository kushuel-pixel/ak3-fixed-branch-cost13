import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix319 : List Int := [-6,1,6,6,1,1]
private def w319_0 : List Int := [1,6,1,-6,-1,-1,-6,1,6,6,1,1]
private theorem k319_0 : ClosedSkeleton12 w319_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w319_1 : List Int := [-1,6,6,1,-6,-1,-6,1,6,6,1,1]
private theorem k319_1 : ClosedSkeleton12 w319_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w319_2 : List Int := [-6,-6,-6,-6,-6,-1,-6,1,6,6,1,1]
private theorem k319_2 : ClosedSkeleton12 w319_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w319_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w319_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w319_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_2 28 (by decide +kernel))
private def w319_3 : List Int := [6,1,1,1,1,1,-6,1,6,6,1,1]
private theorem k319_3 : ClosedSkeleton12 w319_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w319_4 : List Int := [-1,-6,1,-6,1,1,-6,1,6,6,1,1]
private theorem k319_4 : ClosedSkeleton12 w319_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w319_5 : List Int := [1,-6,-6,1,-6,1,-6,1,6,6,1,1]
private theorem k319_5 : ClosedSkeleton12 w319_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w319_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w319_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w319_5 28 (by decide +kernel))
private def w319_6 : List Int := [-1,-1,-1,6,-1,-6,-6,1,6,6,1,1]
private theorem k319_6 : ClosedSkeleton12 w319_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w319_7 : List Int := [1,1,1,6,-1,-6,-6,1,6,6,1,1]
private theorem k319_7 : ClosedSkeleton12 w319_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w319_8 : List Int := [6,-1,-6,-6,-6,-6,-6,1,6,6,1,1]
private theorem k319_8 : ClosedSkeleton12 w319_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w319_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w319_8 28 (by decide +kernel))
def bucket319 : List (List Int) := [w319_0,w319_1,w319_2,w319_3,w319_4,w319_5,w319_6,w319_7,w319_8]
private theorem cov319 : dfaShardWords suffix319 6 = bucket319 := by decide +kernel
theorem close319 (v : List Int) (hv : v ∈ dfaShardWords suffix319 6) : ClosedSkeleton12 v := by
  rw [cov319] at hv
  simp only [bucket319,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k319_0
  · exact hv.symm ▸ k319_1
  · exact hv.symm ▸ k319_2
  · exact hv.symm ▸ k319_3
  · exact hv.symm ▸ k319_4
  · exact hv.symm ▸ k319_5
  · exact hv.symm ▸ k319_6
  · exact hv.symm ▸ k319_7
  · exact hv.symm ▸ k319_8
#print axioms close319
end AK3.Cost13.Batch
