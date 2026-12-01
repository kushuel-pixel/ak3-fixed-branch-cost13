import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix386 : List Int := [6,6,-1,-6,-6,1]
private def w386_0 : List Int := [-1,-6,-6,-6,1,1,6,6,-1,-6,-6,1]
private theorem k386_0 : ClosedSkeleton12 w386_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w386_1 : List Int := [6,6,-1,6,1,1,6,6,-1,-6,-6,1]
private theorem k386_1 : ClosedSkeleton12 w386_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w386_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_1 28 (by decide +kernel))
private def w386_2 : List Int := [-1,6,6,6,1,1,6,6,-1,-6,-6,1]
private theorem k386_2 : ClosedSkeleton12 w386_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w386_3 : List Int := [6,-1,-1,-1,-6,1,6,6,-1,-6,-6,1]
private theorem k386_3 : ClosedSkeleton12 w386_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w386_4 : List Int := [6,1,1,1,-6,1,6,6,-1,-6,-6,1]
private theorem k386_4 : ClosedSkeleton12 w386_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w386_5 : List Int := [-1,-6,1,-6,-6,1,6,6,-1,-6,-6,1]
private theorem k386_5 : ClosedSkeleton12 w386_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w386_5 4 gates3 roots3) links3 = false
    have hp : readPairs w386_5 4 gates3 roots3 = [(code 6,code 8),(code 47,code 11),(code 52,code 39),(code 12,code 22),(code 28,code 47),(code 54,code 20),(code 28,code 53),(code 8,code 41),(code 10,code 19),(code 3,code 5),(code 37,code 8),(code 21,code 56),(code 37,code 47),(code 53,code 59),(code 2,code 4),(code 27,code 51),(code 6,code 53),(code 17,code 45)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w386_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_5 28 (by decide +kernel))
private def w386_6 : List Int := [-6,-1,-1,-1,6,1,6,6,-1,-6,-6,1]
private theorem k386_6 : ClosedSkeleton12 w386_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w386_7 : List Int := [-6,1,1,1,6,1,6,6,-1,-6,-6,1]
private theorem k386_7 : ClosedSkeleton12 w386_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w386_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_7 28 (by decide +kernel))
private def w386_8 : List Int := [1,1,-6,1,6,1,6,6,-1,-6,-6,1]
private theorem k386_8 : ClosedSkeleton12 w386_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w386_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_8 28 (by decide +kernel))
private def w386_9 : List Int := [1,6,6,-1,-1,6,6,6,-1,-6,-6,1]
private theorem k386_9 : ClosedSkeleton12 w386_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w386_10 : List Int := [-1,-1,6,6,-1,6,6,6,-1,-6,-6,1]
private theorem k386_10 : ClosedSkeleton12 w386_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w386_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_10 28 (by decide +kernel))
private def w386_11 : List Int := [1,6,6,1,1,6,6,6,-1,-6,-6,1]
private theorem k386_11 : ClosedSkeleton12 w386_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_11 28 (by decide +kernel))
private def w386_12 : List Int := [-1,-1,6,6,1,6,6,6,-1,-6,-6,1]
private theorem k386_12 : ClosedSkeleton12 w386_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_12 28 (by decide +kernel))
private def w386_13 : List Int := [6,1,6,-1,6,6,6,6,-1,-6,-6,1]
private theorem k386_13 : ClosedSkeleton12 w386_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket386 : List (List Int) := [w386_0,w386_1,w386_2,w386_3,w386_4,w386_5,w386_6,w386_7,w386_8,w386_9,w386_10,w386_11,w386_12,w386_13]
private theorem cov386 : dfaShardWords suffix386 6 = bucket386 := by decide +kernel
theorem close386 (v : List Int) (hv : v ∈ dfaShardWords suffix386 6) : ClosedSkeleton12 v := by
  rw [cov386] at hv
  simp only [bucket386,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k386_0
  · exact hv.symm ▸ k386_1
  · exact hv.symm ▸ k386_2
  · exact hv.symm ▸ k386_3
  · exact hv.symm ▸ k386_4
  · exact hv.symm ▸ k386_5
  · exact hv.symm ▸ k386_6
  · exact hv.symm ▸ k386_7
  · exact hv.symm ▸ k386_8
  · exact hv.symm ▸ k386_9
  · exact hv.symm ▸ k386_10
  · exact hv.symm ▸ k386_11
  · exact hv.symm ▸ k386_12
  · exact hv.symm ▸ k386_13
#print axioms close386
end AK3.Cost13.Batch
