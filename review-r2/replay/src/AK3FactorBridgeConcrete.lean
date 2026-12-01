import AK3FactorBridgeAlgebra
import AK3SchreierModelZ
import AK3FactorWitnessEval

namespace AK3.FactorBridge
open AK3.LabelReplay AK3.LabelReplay.Grounding AK3.LabelReplay.Grounding.EndoLimit
open AK3.LabelReplay.Grounding.Schreier AK3.LabelReplay.Grounding.Schreier.Integer
open AK3.FactorWitness
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def truncatedShift : B →* B := FreeGroup.lift (fun i : Fin 8 =>
  if i.val = 7 then 1 else gen (i.val+2))

def edgeRB : B := denote gen 0 edgeR
def shortDelta : B := readGroup gen [-4,5,1,2,3,4,-6,-5,-4,-3,-2,1]
def compareZ (j : ℤ) (d : B) : B := edgeRB * phiZ j d * edgeRB⁻¹ * d⁻¹

def iterH (s : B →* B) : Nat → (B →* B)
  | 0 => MonoidHom.id B
  | n+1 => s.comp (iterH s n)

theorem iterH_apply (s : B →* B) (n : Nat) (b : B) : iterH s n b = s^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change s (iterH s n b) = _
    rw [ih]

theorem shift_kills_eight (d : B) : truncatedShift^[8] d = 1 := by
  have hh : iterH truncatedShift 8 = 1 := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> decide +kernel
  rw [← iterH_apply,hh]
  rfl

def unknownRead (d : B) := shiftCompare truncatedShift edgeRB d

def target (h : B) := h * shortDelta⁻¹ * h⁻¹

/-- No assumptions on the length of the unknown difference or the conjugator. -/
theorem read_eight {G : Type*} [Group G] (f : B →* G) (d : B) :
    f d = expandedFactors truncatedShift edgeRB (unknownRead d) f 1 8 := by
  rw [expanded_eq,one_mul,inv_one,mul_one]
  exact unfoldRead_sound truncatedShift edgeRB d 8 f (by rw [shift_kills_eight,map_one])

theorem erase_exponent {G : Type*} [Group G] (f : B →* G)
    (hm : f (readGroup gen M) = 1) (hn : f (readGroup gen N) = 1) (j : ℤ) :
    f.comp (phiZ j) = f.comp (phiZ 0) := by
  apply FreeGroup.ext_hom
  intro i
  change f (phiZ j (FreeGroup.of i)) = f (phiZ 0 (FreeGroup.of i))
  simp only [phiZ,FreeGroup.lift_apply_of]
  split
  · simp only [lastImageZ,map_mul,map_inv,map_zpow,hm,hn,one_zpow,inv_one,mul_one]
  · rfl

theorem erase_shift_if_last {G : Type*} [Group G] (f : B →* G)
    (h : f (lastImageZ 0) = 1) : f.comp (phiZ 0) = f.comp truncatedShift := by
  apply FreeGroup.ext_hom
  intro i
  change f (phiZ 0 (FreeGroup.of i)) = f (truncatedShift (FreeGroup.of i))
  simp only [phiZ,truncatedShift,FreeGroup.lift_apply_of]
  split
  · rw [h,map_one]
  · rfl

theorem safe_target {G : Type*} [Group G] (j : ℤ) (d h : B) (f : B →* G)
    (hm : f (readGroup gen M) = 1) (hn : f (readGroup gen N) = 1)
    (hlast : f (lastImageZ 0) = 1) (sol : compareZ j d = target h) :
    f (unknownRead d) = f (target h) :=
  safe_read truncatedShift (phiZ j) edgeRB d (target h) f
    ((erase_exponent f hm hn j).trans (erase_shift_if_last f hlast)) sol

theorem compare_read {G : Type*} [Group G] (j : ℤ) (d h : B) (f : B →* G)
    (hm : f (readGroup gen M) = 1) (hn : f (readGroup gen N) = 1)
    (sol : compareZ j d = target h) :
    f edgeRB * expandedFactors truncatedShift edgeRB (unknownRead d)
      (f.comp (phiZ 0)) 1 8 * (f edgeRB)⁻¹ *
      (expandedFactors truncatedShift edgeRB (unknownRead d) f 1 8)⁻¹ = f (target h) := by
  rw [← read_eight,← read_eight,← erase_exponent f hm hn j]
  have eq := congrArg (fun x => f x) sol
  simpa only [compareZ,map_mul,map_inv,MonoidHom.comp_apply] using eq

theorem readR_fixed :
    readW (groupOps B) FreeGroup.of rWord = edgeRB := by decide +kernel
theorem readT_fixed :
    readW (groupOps B) FreeGroup.of tWord = shortDelta⁻¹ := by decide +kernel

#print axioms compare_read
#print axioms safe_target
#print axioms readR_fixed
#print axioms readT_fixed
end
end AK3.FactorBridge
