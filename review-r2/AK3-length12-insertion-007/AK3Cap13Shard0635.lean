import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix635 : List Int := [-6,-6,1,6,1,-6]
private def w635_0 : List Int := [1,-6,-1,-6,-1,-1,-6,-6,1,6,1,-6]
private theorem k635_0 : ClosedSkeleton12 w635_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w635_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w635_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_0 28 (by decide +kernel))
private def w635_1 : List Int := [1,-6,1,-6,-1,-1,-6,-6,1,6,1,-6]
private theorem k635_1 : ClosedSkeleton12 w635_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w635_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w635_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w635_1 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w635_1 28 gates3 roots3) links3 = false
    have hp : readPairs w635_1 28 gates3 roots3 = [(code 7,code 47),(code 24,code 9),(code 5,code 39),(code 35,code 8),(code 54,code 50),(code 7,code 43),(code 1,code 8),(code 24,code 29),(code 51,code 19),(code 38,code 53),(code 21,code 46),(code 1,code 30),(code 40,code 53),(code 24,code 49),(code 22,code 4),(code 58,code 47),(code 17,code 32),(code 40,code 13)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w635_2 : List Int := [-1,-6,-6,-1,6,-1,-6,-6,1,6,1,-6]
private theorem k635_2 : ClosedSkeleton12 w635_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w635_3 : List Int := [-1,6,-1,6,1,1,-6,-6,1,6,1,-6]
private theorem k635_3 : ClosedSkeleton12 w635_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w635_4 : List Int := [1,6,6,-1,-6,1,-6,-6,1,6,1,-6]
private theorem k635_4 : ClosedSkeleton12 w635_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w635_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w635_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w635_4 28 (by decide +kernel))
private def w635_5 : List Int := [1,6,6,1,-6,1,-6,-6,1,6,1,-6]
private theorem k635_5 : ClosedSkeleton12 w635_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w635_6 : List Int := [1,1,1,1,6,1,-6,-6,1,6,1,-6]
private theorem k635_6 : ClosedSkeleton12 w635_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w635_7 : List Int := [-6,1,-6,-1,-1,-6,-6,-6,1,6,1,-6]
private theorem k635_7 : ClosedSkeleton12 w635_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w635_8 : List Int := [6,6,1,-6,1,-6,-6,-6,1,6,1,-6]
private theorem k635_8 : ClosedSkeleton12 w635_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w635_9 : List Int := [1,6,1,-6,-6,-6,-6,-6,1,6,1,-6]
private theorem k635_9 : ClosedSkeleton12 w635_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket635 : List (List Int) := [w635_0,w635_1,w635_2,w635_3,w635_4,w635_5,w635_6,w635_7,w635_8,w635_9]
private theorem cov635 : dfaShardWords suffix635 6 = bucket635 := by decide +kernel
theorem close635 (v : List Int) (hv : v ∈ dfaShardWords suffix635 6) : ClosedSkeleton12 v := by
  rw [cov635] at hv
  simp only [bucket635,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k635_0
  · exact hv.symm ▸ k635_1
  · exact hv.symm ▸ k635_2
  · exact hv.symm ▸ k635_3
  · exact hv.symm ▸ k635_4
  · exact hv.symm ▸ k635_5
  · exact hv.symm ▸ k635_6
  · exact hv.symm ▸ k635_7
  · exact hv.symm ▸ k635_8
  · exact hv.symm ▸ k635_9
#print axioms close635
end AK3.Cost13.Batch
