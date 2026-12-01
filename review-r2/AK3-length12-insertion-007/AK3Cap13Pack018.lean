import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix75 : List Int := [1,1,6,6,-1,-1]
private def w75_0 : List Int := [1,6,1,1,1,1,1,1,6,6,-1,-1]
private theorem k75_0 : ClosedSkeleton12 w75_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_1 : List Int := [6,1,6,1,1,1,1,1,6,6,-1,-1]
private theorem k75_1 : ClosedSkeleton12 w75_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_1 28 (by decide +kernel))
private def w75_2 : List Int := [-1,-1,-6,-1,-6,1,1,1,6,6,-1,-1]
private theorem k75_2 : ClosedSkeleton12 w75_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_3 : List Int := [-1,-1,-6,1,-6,1,1,1,6,6,-1,-1]
private theorem k75_3 : ClosedSkeleton12 w75_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_4 : List Int := [-6,-6,-6,1,6,1,1,1,6,6,-1,-1]
private theorem k75_4 : ClosedSkeleton12 w75_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_5 : List Int := [6,6,6,1,6,1,1,1,6,6,-1,-1]
private theorem k75_5 : ClosedSkeleton12 w75_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_6 : List Int := [1,-6,-1,6,6,1,1,1,6,6,-1,-1]
private theorem k75_6 : ClosedSkeleton12 w75_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_7 : List Int := [1,-6,1,6,6,1,1,1,6,6,-1,-1]
private theorem k75_7 : ClosedSkeleton12 w75_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_8 : List Int := [-6,-1,-1,-6,1,-6,1,1,6,6,-1,-1]
private theorem k75_8 : ClosedSkeleton12 w75_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w75_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_8 28 (by decide +kernel))
private def w75_9 : List Int := [6,-1,-6,-1,-6,-6,1,1,6,6,-1,-1]
private theorem k75_9 : ClosedSkeleton12 w75_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_10 : List Int := [6,-1,6,-1,-6,-6,1,1,6,6,-1,-1]
private theorem k75_10 : ClosedSkeleton12 w75_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w75_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_10 28 (by decide +kernel))
private def w75_11 : List Int := [6,1,1,-6,-1,6,1,1,6,6,-1,-1]
private theorem k75_11 : ClosedSkeleton12 w75_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_11 28 (by decide +kernel))
private def w75_12 : List Int := [6,1,1,6,-1,6,1,1,6,6,-1,-1]
private theorem k75_12 : ClosedSkeleton12 w75_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w75_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_12 28 (by decide +kernel))
private def w75_13 : List Int := [6,6,6,6,1,6,1,1,6,6,-1,-1]
private theorem k75_13 : ClosedSkeleton12 w75_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w75_14 : List Int := [-6,1,-6,1,6,6,1,1,6,6,-1,-1]
private theorem k75_14 : ClosedSkeleton12 w75_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w75_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w75_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w75_14 28 (by decide +kernel))
def bucket75 : List (List Int) := [w75_0,w75_1,w75_2,w75_3,w75_4,w75_5,w75_6,w75_7,w75_8,w75_9,w75_10,w75_11,w75_12,w75_13,w75_14]
private theorem cov75 : dfaShardWords suffix75 6 = bucket75 := by decide +kernel
theorem close75 (v : List Int) (hv : v ∈ dfaShardWords suffix75 6) : ClosedSkeleton12 v := by
  rw [cov75] at hv
  simp only [bucket75,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k75_0
  · exact hv.symm ▸ k75_1
  · exact hv.symm ▸ k75_2
  · exact hv.symm ▸ k75_3
  · exact hv.symm ▸ k75_4
  · exact hv.symm ▸ k75_5
  · exact hv.symm ▸ k75_6
  · exact hv.symm ▸ k75_7
  · exact hv.symm ▸ k75_8
  · exact hv.symm ▸ k75_9
  · exact hv.symm ▸ k75_10
  · exact hv.symm ▸ k75_11
  · exact hv.symm ▸ k75_12
  · exact hv.symm ▸ k75_13
  · exact hv.symm ▸ k75_14
#print axioms close75
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix76 : List Int := [-6,1,6,6,-1,-1]
private def w76_0 : List Int := [1,6,1,6,-1,-1,-6,1,6,6,-1,-1]
private theorem k76_0 : ClosedSkeleton12 w76_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w76_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_0 28 (by decide +kernel))
private def w76_1 : List Int := [6,1,6,6,-1,-1,-6,1,6,6,-1,-1]
private theorem k76_1 : ClosedSkeleton12 w76_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_2 : List Int := [6,6,-1,-1,-6,-1,-6,1,6,6,-1,-1]
private theorem k76_2 : ClosedSkeleton12 w76_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w76_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_2 28 (by decide +kernel))
private def w76_3 : List Int := [-1,6,6,-1,-6,-1,-6,1,6,6,-1,-1]
private theorem k76_3 : ClosedSkeleton12 w76_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_4 : List Int := [-6,-1,-1,6,6,-1,-6,1,6,6,-1,-1]
private theorem k76_4 : ClosedSkeleton12 w76_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_5 : List Int := [-1,-6,-1,-6,1,1,-6,1,6,6,-1,-1]
private theorem k76_5 : ClosedSkeleton12 w76_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w76_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_5 28 (by decide +kernel))
private def w76_6 : List Int := [-6,1,6,6,1,1,-6,1,6,6,-1,-1]
private theorem k76_6 : ClosedSkeleton12 w76_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_7 : List Int := [-6,-6,-1,-1,-6,1,-6,1,6,6,-1,-1]
private theorem k76_7 : ClosedSkeleton12 w76_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_8 : List Int := [1,-6,-6,1,6,1,-6,1,6,6,-1,-1]
private theorem k76_8 : ClosedSkeleton12 w76_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w76_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_8 28 (by decide +kernel))
private def w76_9 : List Int := [6,-1,-1,6,6,1,-6,1,6,6,-1,-1]
private theorem k76_9 : ClosedSkeleton12 w76_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_10 : List Int := [6,6,-1,-6,-1,-6,-6,1,6,6,-1,-1]
private theorem k76_10 : ClosedSkeleton12 w76_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_11 : List Int := [-6,-1,-6,1,1,-6,-6,1,6,6,-1,-1]
private theorem k76_11 : ClosedSkeleton12 w76_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w76_12 : List Int := [-1,-1,6,-1,-6,-6,-6,1,6,6,-1,-1]
private theorem k76_12 : ClosedSkeleton12 w76_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w76_12 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w76_12 16 gates3 roots3) links3 = false
    have hp : readPairs w76_12 16 gates3 roots3 = [(code 39,code 47),(code 43,code 11),(code 7,code 39),(code 46,code 14),(code 52,code 50),(code 2,code 36),(code 19,code 8),(code 30,code 41),(code 1,code 19),(code 32,code 55),(code 10,code 46),(code 52,code 31),(code 4,code 53),(code 13,code 59),(code 40,code 4),(code 50,code 33),(code 2,code 32),(code 10,code 25)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w76_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w76_12 28 (by decide +kernel))
def bucket76 : List (List Int) := [w76_0,w76_1,w76_2,w76_3,w76_4,w76_5,w76_6,w76_7,w76_8,w76_9,w76_10,w76_11,w76_12]
private theorem cov76 : dfaShardWords suffix76 6 = bucket76 := by decide +kernel
theorem close76 (v : List Int) (hv : v ∈ dfaShardWords suffix76 6) : ClosedSkeleton12 v := by
  rw [cov76] at hv
  simp only [bucket76,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k76_0
  · exact hv.symm ▸ k76_1
  · exact hv.symm ▸ k76_2
  · exact hv.symm ▸ k76_3
  · exact hv.symm ▸ k76_4
  · exact hv.symm ▸ k76_5
  · exact hv.symm ▸ k76_6
  · exact hv.symm ▸ k76_7
  · exact hv.symm ▸ k76_8
  · exact hv.symm ▸ k76_9
  · exact hv.symm ▸ k76_10
  · exact hv.symm ▸ k76_11
  · exact hv.symm ▸ k76_12
#print axioms close76
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix77 : List Int := [6,1,6,6,-1,-1]
private def w77_0 : List Int := [-1,6,1,-6,-1,-1,6,1,6,6,-1,-1]
private theorem k77_0 : ClosedSkeleton12 w77_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w77_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_0 28 (by decide +kernel))
private def w77_1 : List Int := [-1,6,1,6,-1,-1,6,1,6,6,-1,-1]
private theorem k77_1 : ClosedSkeleton12 w77_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_1 28 (by decide +kernel))
private def w77_2 : List Int := [6,6,1,1,-6,-1,6,1,6,6,-1,-1]
private theorem k77_2 : ClosedSkeleton12 w77_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w77_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_2 28 (by decide +kernel))
private def w77_3 : List Int := [-1,-1,-1,-1,6,-1,6,1,6,6,-1,-1]
private theorem k77_3 : ClosedSkeleton12 w77_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_4 : List Int := [-6,1,1,6,6,-1,6,1,6,6,-1,-1]
private theorem k77_4 : ClosedSkeleton12 w77_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w77_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w77_4 28 (by decide +kernel))
private def w77_5 : List Int := [-6,-1,6,6,1,1,6,1,6,6,-1,-1]
private theorem k77_5 : ClosedSkeleton12 w77_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_6 : List Int := [-1,-6,-6,1,-6,1,6,1,6,6,-1,-1]
private theorem k77_6 : ClosedSkeleton12 w77_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w77_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w77_6 28 (by decide +kernel))
private def w77_7 : List Int := [-1,-6,-6,1,6,1,6,1,6,6,-1,-1]
private theorem k77_7 : ClosedSkeleton12 w77_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_8 : List Int := [6,1,-6,-1,-1,6,6,1,6,6,-1,-1]
private theorem k77_8 : ClosedSkeleton12 w77_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_9 : List Int := [6,6,1,-6,-1,6,6,1,6,6,-1,-1]
private theorem k77_9 : ClosedSkeleton12 w77_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_10 : List Int := [-6,1,-6,1,1,6,6,1,6,6,-1,-1]
private theorem k77_10 : ClosedSkeleton12 w77_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_11 : List Int := [-6,-6,1,-6,1,6,6,1,6,6,-1,-1]
private theorem k77_11 : ClosedSkeleton12 w77_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_12 : List Int := [-1,-1,6,-1,6,6,6,1,6,6,-1,-1]
private theorem k77_12 : ClosedSkeleton12 w77_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w77_13 : List Int := [-1,6,-1,6,6,6,6,1,6,6,-1,-1]
private theorem k77_13 : ClosedSkeleton12 w77_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket77 : List (List Int) := [w77_0,w77_1,w77_2,w77_3,w77_4,w77_5,w77_6,w77_7,w77_8,w77_9,w77_10,w77_11,w77_12,w77_13]
private theorem cov77 : dfaShardWords suffix77 6 = bucket77 := by decide +kernel
theorem close77 (v : List Int) (hv : v ∈ dfaShardWords suffix77 6) : ClosedSkeleton12 v := by
  rw [cov77] at hv
  simp only [bucket77,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k77_0
  · exact hv.symm ▸ k77_1
  · exact hv.symm ▸ k77_2
  · exact hv.symm ▸ k77_3
  · exact hv.symm ▸ k77_4
  · exact hv.symm ▸ k77_5
  · exact hv.symm ▸ k77_6
  · exact hv.symm ▸ k77_7
  · exact hv.symm ▸ k77_8
  · exact hv.symm ▸ k77_9
  · exact hv.symm ▸ k77_10
  · exact hv.symm ▸ k77_11
  · exact hv.symm ▸ k77_12
  · exact hv.symm ▸ k77_13
#print axioms close77
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix78 : List Int := [-1,6,6,6,-1,-1]
private def w78_0 : List Int := [6,-1,-6,1,-6,-1,-1,6,6,6,-1,-1]
private theorem k78_0 : ClosedSkeleton12 w78_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w78_1 : List Int := [6,-1,6,1,-6,-1,-1,6,6,6,-1,-1]
private theorem k78_1 : ClosedSkeleton12 w78_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w78_2 : List Int := [-1,-6,-1,-1,6,-1,-1,6,6,6,-1,-1]
private theorem k78_2 : ClosedSkeleton12 w78_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w78_3 : List Int := [-1,6,1,-6,-1,-6,-1,6,6,6,-1,-1]
private theorem k78_3 : ClosedSkeleton12 w78_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w78_4 : List Int := [-1,6,1,6,-1,-6,-1,6,6,6,-1,-1]
private theorem k78_4 : ClosedSkeleton12 w78_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w78_5 : List Int := [1,6,-1,-6,1,-6,-1,6,6,6,-1,-1]
private theorem k78_5 : ClosedSkeleton12 w78_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w78_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w78_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w78_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w78_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w78_5 28 (by decide +kernel))
private def w78_6 : List Int := [6,6,1,1,-6,-6,-1,6,6,6,-1,-1]
private theorem k78_6 : ClosedSkeleton12 w78_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w78_7 : List Int := [-6,-1,-1,-1,-1,6,-1,6,6,6,-1,-1]
private theorem k78_7 : ClosedSkeleton12 w78_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket78 : List (List Int) := [w78_0,w78_1,w78_2,w78_3,w78_4,w78_5,w78_6,w78_7]
private theorem cov78 : dfaShardWords suffix78 6 = bucket78 := by decide +kernel
theorem close78 (v : List Int) (hv : v ∈ dfaShardWords suffix78 6) : ClosedSkeleton12 v := by
  rw [cov78] at hv
  simp only [bucket78,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k78_0
  · exact hv.symm ▸ k78_1
  · exact hv.symm ▸ k78_2
  · exact hv.symm ▸ k78_3
  · exact hv.symm ▸ k78_4
  · exact hv.symm ▸ k78_5
  · exact hv.symm ▸ k78_6
  · exact hv.symm ▸ k78_7
#print axioms close78
end AK3.Cost13.Batch
